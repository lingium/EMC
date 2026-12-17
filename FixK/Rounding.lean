module

public import Common.ResourceRounding

/-!
# Separating a system of distinct finite menus

A point in the convex hull of joint choices gives each color its own
probability vector. Sparse rounding incurs an error proportional to the
number of shared constraints, independently of the number of colors.
-/

@[expose] public section

open Finset LargeKT

namespace FixK

variable {C Q : Type*} [Fintype C] [Fintype Q] {T : C → Type*}

/-- Round a convex combination of joint choices, tracking a separate reward
coordinate. The data can vary with the color. -/
theorem round_joint_choices (a : ∀ i, T i → Q → ℝ) (g : ∀ i, T i → ℝ)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (ha : ∀ i e q, |a i e q| ≤ R) (hg : ∀ i e, |g i e| ≤ B)
    {y : Option Q → ℝ}
    (hy : y ∈ convexHull ℝ (Set.range fun f : ∀ i, T i =>
      resourceVector (fun q => ∑ i, a i (f i) q) (∑ i, g i (f i)))) :
    ∃ f : ∀ i, T i, (∀ q, |(∑ i, a i (f i) q) - y (some q)| ≤ 2 * (Fintype.card Q : ℝ) * R) ∧
      -y none - 2 * (Fintype.card Q : ℝ) * B ≤ ∑ i, g i (f i) := by
  classical
  obtain ⟨ι, inst, z, w, hsub, -, hw, hsum, rfl⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  have hlift (j : ι) : ∃ f : ∀ i, T i,
      resourceVector (fun q => ∑ i, a i (f i) q) (∑ i, g i (f i)) = z j :=
    hsub ⟨j, rfl⟩
  choose e he using hlift
  have hone (i : C) : ∑ p : C × ι with p.1 = i, w p.2 = 1 := by
    rw [sum_filter, Fintype.sum_prod_type_right]
    simpa using hsum
  obtain ⟨f, hf, hres, hgain⟩ := round_colored_resources
    (Prod.fst : C × ι → C) (fun p => a p.1 (e p.2 p.1)) (fun p => g p.1 (e p.2 p.1))
    (fun p => w p.2) (fun p => (hw p.2).le) hone hR hB
    (fun _ => ha _ _) (fun _ => hg _ _)
  let r (i : C) := (f i).2
  have hfr (i : C) : f i = (i, r i) := Prod.ext (hf i).1 rfl
  rw [funext hfr] at hres hgain
  refine ⟨fun i => e (r i) i, ?_, ?_⟩
  · intro q
    specialize hres q
    rw [Finset.sum_apply]
    simp only [Fintype.sum_prod_type_right, ← mul_sum] at hres
    simp only [← he, Pi.smul_apply, smul_eq_mul, resourceVector]
    exact hres
  · rw [Finset.sum_apply]
    simp only [Fintype.sum_prod_type_right, ← mul_sum] at hgain
    simp only [← he, Pi.smul_apply, smul_eq_mul, resourceVector, mul_neg, sum_neg_distrib, neg_neg]
    exact hgain

variable [∀ i, Fintype (T i)]

/-- An infeasible system of integral choices admits a common price vector.
The capacity and reward target in this statement are totals over all colors. -/
theorem joint_separation (a : ∀ i, T i → Q → ℝ) (g : ∀ i, T i → ℝ)
    (b : Q → ℝ) (G : ℝ) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (ha : ∀ i e q, |a i e q| ≤ R) (hg : ∀ i e, |g i e| ≤ B)
    (hno : ¬ ∃ f : ∀ i, T i, (∀ q, ∑ i, a i (f i) q ≤ b q) ∧ G ≤ ∑ i, g i (f i)) :
    ∃ (u : Q → ℝ) (σ : ℝ), (∀ q, 0 ≤ u q) ∧ 0 ≤ σ ∧
      ∀ f : ∀ i, T i,
        (∑ q, u q * (b q - 2 * (Fintype.card Q : ℝ) * R)) -
          σ * (G + 2 * (Fintype.card Q : ℝ) * B) <
        ∑ i, ((∑ q, u q * a i (f i) q) - σ * g i (f i)) := by
  classical
  have hinf : ∀ y ∈ convexHull ℝ (Set.range fun f : ∀ i, T i =>
      resourceVector (fun q => ∑ i, a i (f i) q) (∑ i, g i (f i))),
      ¬ y ≤ resourceVector (fun q => b q - 2 * (Fintype.card Q : ℝ) * R)
        (G + 2 * (Fintype.card Q : ℝ) * B) := by
    intro y hy hc
    obtain ⟨f, hf, hgain⟩ := round_joint_choices a g hR hB ha hg hy
    apply hno
    refine ⟨f, fun q => ?_, ?_⟩
    · have hq := hc (some q)
      simp only [resourceVector] at hq
      linarith [(abs_le.mp (hf q)).2]
    · have hnone := hc none
      simp only [resourceVector] at hnone
      linarith
  obtain ⟨u, σ, hu, hσ, hsep⟩ := resource_separation
    (fun (f : ∀ i, T i) q => ∑ i, a i (f i) q) (fun f => ∑ i, g i (f i)) _ _ hinf
  refine ⟨u, σ, hu, hσ, fun f => ?_⟩
  rw [sum_sub_distrib, sum_comm, ← mul_sum]
  simpa only [mul_sum] using hsep f

/-- The same separation when no reward is prescribed. -/
theorem joint_capacity_separation (a : ∀ i, T i → Q → ℝ)
    (b : Q → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i e q, |a i e q| ≤ R)
    (hno : ¬ ∃ f : ∀ i, T i, ∀ q, ∑ i, a i (f i) q ≤ b q) :
    ∃ u : Q → ℝ, (∀ q, 0 ≤ u q) ∧
      ∀ f : ∀ i, T i, (∑ q, u q * (b q - 2 * (Fintype.card Q : ℝ) * R)) <
        ∑ i, ∑ q, u q * a i (f i) q := by
  obtain ⟨u, σ, hu, -, hsep⟩ := joint_separation a (fun _ _ => 0) b 0 hR
    (le_refl (0 : ℝ)) ha (by simp) (fun ⟨f, hf, _⟩ => hno ⟨f, hf⟩)
  exact ⟨u, hu, fun f => by simpa using hsep f⟩

/-- Minimizing separately on each menu turns a strict inequality for all
joint selections into one strict inequality per color. -/
theorem centered_thresholds [Nonempty C] [∀ i, Nonempty (T i)]
    (d : ∀ i, T i → ℝ) (r : ℝ)
    (h : ∀ f : ∀ i, T i, (Fintype.card C : ℝ) * r < ∑ i, d i (f i)) :
    ∃ l : C → ℝ, ∑ i, l i = 0 ∧ ∀ i e, r + l i < d i e := by
  classical
  have hmin (i : C) : ∃ e, ∀ e', d i e ≤ d i e' := by
    obtain ⟨e, -, he⟩ := exists_min_image _ (d i) univ_nonempty
    exact ⟨e, fun e' => he e' (mem_univ _)⟩
  choose f hf using hmin
  let m := (∑ i, d i (f i)) / (Fintype.card C : ℝ)
  have hpos : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hm : r < m := (lt_div_iff₀' hpos).mpr (h f)
  refine ⟨fun i => d i (f i) - m, ?_, fun i e => ?_⟩
  · rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    unfold m
    rw [mul_div_cancel₀ _ hpos.ne', sub_self]
  · linarith [hf i e]

/-- Each menu has its own threshold. The thresholds sum to zero, and the
same price vector acts on all menus. Capacity and reward here are per row. -/
theorem colored_integer_separation {t : ℕ} (ht : 0 < t)
    {A : Fin t → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (a : ∀ i, A i → Q → ℝ) (g : ∀ i, A i → ℝ) (b c : Q → ℝ)
    (ρ R B : ℝ) (ha : ∀ i e q, |a i e q - c q| ≤ R) (hg : ∀ i e, |g i e| ≤ B)
    (hno : ¬ ∃ f : ∀ i, A i, (∀ q, ∑ i, a i (f i) q ≤ t * b q) ∧
      t * ρ < ∑ i, g i (f i)) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    ∃ (u : Q → ℝ) (σ : ℝ) (l : Fin t → ℝ), (∀ q, 0 ≤ u q) ∧ 0 ≤ σ ∧
      ∑ i, l i = 0 ∧ ∀ i e, (∑ q, u q * (b q - 2 * (Fintype.card Q : ℝ) * R / t)) -
        σ * (ρ + (2 * (Fintype.card Q : ℝ) * B + 1) / t) + l i <
          (∑ q, u q * a i e q) - σ * g i e := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  obtain ⟨u, σ, hu, hσ, hsep⟩ := joint_separation
    (fun i e q => a i e q - c q) g (fun q => t * (b q - c q)) (t * ρ + 1)
    hR hB ha hg (by
      rintro ⟨f, hf, hgain⟩
      apply hno
      refine ⟨f, fun q => ?_, by linarith⟩
      specialize hf q
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub] at hf
      exact (sub_le_sub_iff_right _).mp hf)
  have hthreshold := centered_thresholds (fun i e => (∑ q, u q * a i e q) - σ * g i e)
    ((∑ q, u q * (b q - 2 * (Fintype.card Q : ℝ) * R / t)) -
      σ * (ρ + (2 * (Fintype.card Q : ℝ) * B + 1) / t))
  suffices hx : ∀ f : ∀ i, A i, (Fintype.card (Fin t) : ℝ) *
      ((∑ q, u q * (b q - 2 * (Fintype.card Q : ℝ) * R / t)) -
        σ * (ρ + (2 * (Fintype.card Q : ℝ) * B + 1) / t)) <
      ∑ i, ((∑ q, u q * a i (f i) q) - σ * g i (f i)) by
    obtain ⟨l, hl, he⟩ := hthreshold hx
    exact ⟨u, σ, l, hu, hσ, hl, he⟩
  intro f
  specialize hsep f
  rw [Fintype.card_fin, mul_sub, mul_sum, mul_left_comm (t : ℝ) σ,
    mul_add, mul_div_cancel₀ _ ht'.ne']
  conv_lhs =>
    lhs
    enter [2, q]
    rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ ht'.ne']
  simp only [mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add] at hsep ⊢
  simp only [mul_left_comm (t : ℝ) (u _), mul_sum] at hsep ⊢
  linarith

end FixK
