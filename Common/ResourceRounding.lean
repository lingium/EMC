module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Common.Separation

/-!
# Integer rounding and separation for finitely many types

Carathéodory's theorem reduces the support to at most `D + 2` types while
preserving every resource and the reward. Rounding down leaves a shortfall
strictly smaller than the support size. Each bounded coordinate therefore incurs
an error of at most `2(D + 1)` times its bound.
-/

@[expose] public section

open Finset

namespace LargeKT

/-- Round a probability vector on a small simplex to integer counts totaling exactly `s`. -/
theorem round_simplex_weights {ι : Type*} [Fintype ι] {D : ℕ} (s : ℕ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hcard : Fintype.card ι ≤ D + 1) :
    ∃ m : ι → ℕ, ∑ i, m i = s ∧ ∑ i, |(m i : ℝ) - s * w i| ≤ 2 * (D : ℝ) := by
  classical
  have hne : Nonempty ι := by
    by_contra! h
    simp at hsum
  let j := Classical.choice hne
  let l := fun i => ⌊(s : ℝ) * w i⌋₊
  have hl : ∀ i, (l i : ℝ) ≤ s * w i :=
    fun i => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw i))
  have hlSum : ∑ i, l i ≤ s := by
    have h := sum_le_sum (s := univ) (fun i _ => hl i)
    rw [← mul_sum, hsum, mul_one, ← Nat.cast_sum] at h
    exact_mod_cast h
  have hlt : s < ∑ i, l i + Fintype.card ι := by
    have h := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
      (fun i _ => Nat.lt_floor_add_one ((s : ℝ) * w i))
    rw [← mul_sum, hsum, mul_one, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_one, ← Nat.cast_sum] at h
    exact_mod_cast h
  let m := fun i => l i + if i = j then (s - ∑ i, l i) else 0
  have hm : ∑ i, m i = s := by
    simp [m, sum_add_distrib, Nat.add_sub_of_le hlSum]
  refine ⟨m, hm, ?_⟩
  have hD : (s : ℝ) ≤ (∑ i, (l i : ℝ)) + D := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show s ≤ (∑ i, l i) + D by omega)
  calc
    _ ≤ ∑ i, ((m i : ℝ) + s * w i - 2 * l i) := by
      refine sum_le_sum ?_
      intro i _
      have hml : (l i : ℝ) ≤ m i := Nat.cast_le.mpr (Nat.le_add_right _ _)
      exact abs_le.mpr ⟨by linarith [hl i], by linarith [hl i]⟩
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← Nat.cast_sum, hm, ← mul_sum, hsum,
        ← mul_sum]
      linarith


variable {Q T : Type*} [Fintype Q]

/-- For a point in a finite-dimensional convex hull, choose exactly `s` original vectors
with repetition. The error in each coordinate depends only on the dimension and the
bound for that coordinate. -/
theorem round_convex_hull (s : ℕ) (v : T → Q → ℝ) (R : Q → ℝ)
    (hv : ∀ τ q, |v τ q| ≤ R q) {y : Q → ℝ} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ f : Fin s → T, ∀ q, |(∑ i, v (f i) q) - s * y q| ≤ 2 * (Fintype.card Q : ℝ) * R q := by
  classical
  obtain ⟨ι, inst, z, w, hsub, h_indep, hw, hw_sum, hy_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  have hcard : Fintype.card ι ≤ Fintype.card Q + 1 := by
    refine h_indep.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
    rw [← Module.finrank_pi ℝ (ι := Q)]
    exact Submodule.finrank_le _
  have hlift : ∀ i, ∃ τ, v τ = z i := fun i => hsub ⟨i, rfl⟩
  choose τ hτ using hlift
  obtain ⟨m, hm, herr⟩ := round_simplex_weights s w (fun i => (hw i).le) hw_sum hcard
  have hmcard : Fintype.card (Σ i, Fin (m i)) = s := by
    simp [Fintype.card_sigma, hm]
  let e := (Fintype.equivFinOfCardEq hmcard).symm
  refine ⟨fun j => τ (e j).1, ?_⟩
  intro q
  have hyq : ∑ i, w i * z i q = y q := by
    rw [← hy_eq, Finset.sum_apply]
    rfl
  have hz (i : ι) : |z i q| ≤ R q := hτ i ▸ hv (τ i) q
  have hR : 0 ≤ R q := by
    by_contra! h
    have he : IsEmpty ι := ⟨fun i => (not_lt.mpr ((abs_nonneg _).trans (hz i))) h⟩
    simp at hw_sum
  have hrows : ∑ j, v (τ (e j).1) q = ∑ i, (m i : ℝ) * z i q := by
    have hs := e.sum_comp (fun j : Σ i, Fin (m i) => v (τ j.1) q)
    rw [Fintype.sum_sigma] at hs
    simpa only [hτ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
  rw [hrows, ← hyq, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |(m i : ℝ) - s * w i| * R q := by
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
      intro i _
      rw [← mul_assoc, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right herr hR


/-- Round resources and rewards given per-row capacities and reward targets. A common term
`c` may be subtracted from the resources. -/
theorem round_resources {s : ℕ} (hs : 0 < s) (a : T → Q → ℝ) (g : T → ℝ)
    (b c : Q → ℝ) (ρ R B : ℝ)
    (ha : ∀ τ q, |a τ q - c q| ≤ R) (hg : ∀ τ, |g τ| ≤ B)
    {y : Option Q → ℝ}
    (hy : y ∈ convexHull ℝ (Set.range fun τ =>
      resourceVector (fun q => a τ q - c q) (g τ)))
    (hcap : y ≤ resourceVector
      (fun q => b q - 2 * (Fintype.card Q + 1 : ℝ) * R / s - c q)
      (ρ + (2 * (Fintype.card Q + 1 : ℝ) * B + 1) / s)) :
    ∃ f : Fin s → T, (∀ q, ∑ i, a (f i) q ≤ s * b q) ∧ s * ρ < ∑ i, g (f i) := by
  let bound : Option Q → ℝ := fun q => match q with
    | none => B
    | some _ => R
  have hv (τ : T) (q : Option Q) : |resourceVector (fun p => a τ p - c p) (g τ) q| ≤ bound q := by
    cases q with
    | none => simpa [resourceVector, bound] using hg τ
    | some q => exact ha τ q
  obtain ⟨f, hf⟩ := round_convex_hull s _ bound hv hy
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hf
  refine ⟨f, ?_, ?_⟩
  · intro q
    have hc := mul_le_mul_of_nonneg_left (hcap (some q)) hs'.le
    have he := (abs_le.mp (hf (some q))).2
    simp only [resourceVector, bound, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hs'.ne'] at hc he
    linarith
  · have hc := mul_le_mul_of_nonneg_left (hcap none) hs'.le
    have he := (abs_le.mp (hf none)).2
    simp only [resourceVector, bound, sum_neg_distrib, mul_neg, mul_add, mul_div_cancel₀ _ hs'.ne']
      at hc he
    linarith

/-- If no `s` actual types satisfy the integer constraints, strict separation holds with an
allowance for rounding. First separate the centered resources, then cancel the common
terms. -/
theorem integer_resource_separation [Fintype T] {s : ℕ} (hs : 0 < s)
    (a : T → Q → ℝ) (g : T → ℝ) (b c : Q → ℝ) (ρ R B : ℝ)
    (ha : ∀ τ q, |a τ q - c q| ≤ R) (hg : ∀ τ, |g τ| ≤ B)
    (hno : ¬ ∃ f : Fin s → T, (∀ q, ∑ i, a (f i) q ≤ s * b q) ∧ s * ρ < ∑ i, g (f i)) :
    ∃ (u : Q → ℝ) (σ : ℝ), (∀ q, 0 ≤ u q) ∧ 0 ≤ σ ∧
      ∀ τ, (∑ q, u q * (b q - 2 * (Fintype.card Q + 1 : ℝ) * R / s)) -
        σ * (ρ + (2 * (Fintype.card Q + 1 : ℝ) * B + 1) / s) <
          (∑ q, u q * a τ q) - σ * g τ := by
  obtain ⟨u, σ, hu, hσ, hsep⟩ := resource_separation (fun τ q => a τ q - c q) g
    (fun q => b q - 2 * (Fintype.card Q + 1 : ℝ) * R / s - c q)
    (ρ + (2 * (Fintype.card Q + 1 : ℝ) * B + 1) / s)
    (fun _ hy hc => hno (round_resources hs a g b c ρ R B ha hg hy hc))
  refine ⟨u, σ, hu, hσ, fun τ => ?_⟩
  specialize hsep τ
  simp only [mul_sub, sum_sub_distrib] at hsep ⊢
  linarith


/-- Price separation for prefix resources, by type. The quantity `δ q` covers the per-row
capacity gap between the source and target cuts at `q`. The last two terms are the
rounding costs for resources and rewards. -/
theorem integer_prefix_separation [Fintype T] {s N : ℕ} (hs : 0 < s)
    (E : T → Finset ℕ) (x : Q → ℕ) (g : T → ℝ) (b c δ : Q → ℝ) (ρ R B : ℝ)
    (hx : ∀ q, x q ≤ N) (hδ : ∀ q, (x q : ℝ) / s - b q ≤ δ q)
    (ha : ∀ τ q, |((E τ ∩ range (x q)).card : ℝ) - c q| ≤ R)
    (hg : ∀ τ, |g τ| ≤ B)
    (hno : ¬ ∃ f : Fin s → T, (∀ q, ∑ i, ((E (f i) ∩ range (x q)).card : ℝ) ≤ s * b q) ∧
      s * ρ < ∑ i, g (f i)) :
    ∃ (u : Q → ℝ) (σ : ℝ), (∀ q, 0 ≤ u q) ∧ 0 ≤ σ ∧
      ∀ τ, σ * g τ < (∑ i ∈ E τ, prefixPrice x u i) - (∑ i ∈ range N, prefixPrice x u i) / s +
        (σ * ρ + (∑ q, u q * δ q) +
          (∑ q, u q) * (2 * (Fintype.card Q + 1 : ℝ) * R / s) +
          σ * ((2 * (Fintype.card Q + 1 : ℝ) * B + 1) / s)) := by
  obtain ⟨u, σ, hu, hσ, hsep⟩ := integer_resource_separation hs
    (fun τ q => ((E τ ∩ range (x q)).card : ℝ)) g b c ρ R B ha hg hno
  refine ⟨u, σ, hu, hσ, fun τ => ?_⟩
  have h := prefixPrice_bound (u := u) (t := s) hx (E τ) (fun _ => 0)
    (fun q => b q - 2 * (Fintype.card Q + 1 : ℝ) * R / s) σ (g τ)
    (ρ + (2 * (Fintype.card Q + 1 : ℝ) * B + 1) / s) (by simpa using hsep τ)
  refine lt_of_lt_of_le h (add_le_add_right ?_ _)
  have hd : (∑ q, u q * ((x q : ℝ) / s - b q)) ≤ ∑ q, u q * δ q :=
    sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hδ q) (hu q))
  simp only [sub_sub_eq_add_sub, mul_add, mul_sub, sum_sub_distrib, sum_add_distrib, ← sum_mul]
    at hd ⊢
  linarith



section Colored

variable {C : Type*} [Fintype C] [Fintype T]

/-- Choose a nonnegative solution with minimal support, preserving the linear constraints
without decreasing the reward. The hypothesis `hmass` says that the constraints
determine the total mass linearly. -/
theorem sparse_resource_weights (v : T → Q → ℝ) (g w : T → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hmass : ∀ r : T → ℝ, (∑ i, r i • v i) = 0 → ∑ i, r i = 0) :
    ∃ y : T → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, w i = 0 → y i = 0) ∧
      (∑ i, y i • v i) = ∑ i, w i • v i ∧ (∑ i, w i * g i) ≤ ∑ i, y i * g i ∧
      (univ.filter fun i => y i ≠ 0).card ≤ Fintype.card Q := by
  classical
  let A : Set (T → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ (∀ i, w i = 0 → x i = 0) ∧
    (∑ i, x i • v i) = ∑ i, w i • v i ∧ (∑ i, w i * g i) ≤ ∑ i, x i * g i}
  have hA : A.Nonempty := ⟨w, hw, fun _ => id, rfl, le_rfl⟩
  let supp := fun x : T → ℝ => univ.filter fun i => x i ≠ 0
  let size := fun x => (supp x).card
  let y := Function.argminOn size A hA
  obtain ⟨hy, hwy, hvy, hgy⟩ := (show y ∈ A from Function.argminOn_mem size A hA)
  refine ⟨y, hy, hwy, hvy, hgy, ?_⟩
  let S := supp y
  have hmem (i : T) : i ∈ S ↔ y i ≠ 0 := by simp [S, supp]
  by_contra! hlarge
  have hdep : ¬ LinearIndependent ℝ (fun i : S => v i.val) := by
    intro hind
    have h := hind.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi] at h
    exact not_le.mpr hlarge h
  obtain ⟨a, ha, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let d := fun i => if h : i ∈ S then a ⟨i, h⟩ else 0
  have hd : ∑ i, d i • v i = 0 := by
    calc
      _ = ∑ i ∈ S, d i • v i := (sum_subset (subset_univ _) (fun i _ hi => by simp [d, hi])).symm
      _ = _ := by
        rw [← sum_coe_sort S (fun i => d i • v i)]
        have hcoe (i : S) : d i.val = a i := by simp [d, i.property]
        simpa only [hcoe] using ha
  have hd0 : ∀ i, y i = 0 → d i = 0 := by
    intro i hi
    have hnot := mt (hmem i).mp (not_not.mpr hi)
    simp [d, hnot]
  have hdj : d j.val ≠ 0 := by simpa [d, j.property] using hj
  have hdir : ∃ r : T → ℝ, ∑ i, r i • v i = 0 ∧ (∀ i, y i = 0 → r i = 0) ∧
      r j.val ≠ 0 ∧ (∑ i, r i * g i) ≤ 0 := by
    by_cases h : (∑ i, d i * g i) ≤ 0
    · exact ⟨d, hd, hd0, hdj, h⟩
    · refine ⟨fun i => -d i, ?_, fun i hi => by simp [hd0 i hi], neg_ne_zero.mpr hdj, ?_⟩
      · simp [neg_smul, sum_neg_distrib, hd]
      · simpa only [neg_mul, sum_neg_distrib, neg_nonpos] using le_of_not_ge h
  obtain ⟨r, hr, hr0, hrj, hgr⟩ := hdir
  have hpos : (univ.filter fun i => 0 < r i).Nonempty := by
    by_contra h
    have hnonpos : ∀ i ∈ univ, r i ≤ 0 := by
      intro i _
      by_contra! hi
      exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    exact hrj ((sum_eq_zero_iff_of_nonpos hnonpos).mp (hmass r hr) j.val (mem_univ _))
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image _ (fun i => y i / r i) hpos
  have hra : 0 < r a₀ := (mem_filter.mp ha₀).2
  let θ := y a₀ / r a₀
  have hθ : 0 ≤ θ := div_nonneg (hy _) hra.le
  let z := fun i => y i - θ * r i
  have hz0 : ∀ i, y i = 0 → z i = 0 := by
    intro i hi
    simp [z, hr0 i hi, hi]
  have hz : z ∈ A := by
    refine ⟨?_, fun i hi => hz0 i (hwy i hi), ?_, ?_⟩
    · intro i
      refine sub_nonneg.mpr ?_
      by_cases hi : 0 < r i
      · exact (le_div_iff₀ hi).mp (hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hθ (not_lt.mp hi)).trans (hy i)
    · simp only [z, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hr, smul_zero, sub_zero, hvy]
    · simp only [z, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      exact hgy.trans (by linarith [mul_nonpos_of_nonneg_of_nonpos hθ hgr])
  have hsubset : supp z ⊆ S := by
    intro i hi
    exact (hmem i).mpr (mt (hz0 i) (mem_filter.mp hi).2)
  have hsmaller : supp z ⊂ S := by
    refine (ssubset_iff_of_subset hsubset).mpr ⟨a₀, (hmem _).mpr (mt (hr0 _) hra.ne'), ?_⟩
    simp [supp, z, θ, div_mul_cancel₀ _ hra.ne']
  exact not_le.mpr (card_lt_card hsmaller) (Function.argminOn_le size A hz)


variable [DecidableEq C]

/-- In the colored case, each color has total mass one and the support has at most `#Q`
additional points. -/
theorem sparse_colored_weights (color : T → C) (a : T → Q → ℝ) (g w : T → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hone : ∀ c, ∑ i with color i = c, w i = 1) :
    ∃ y : T → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, w i = 0 → y i = 0) ∧
      (∀ c, ∑ i with color i = c, y i = 1) ∧
      (∀ q, (∑ i, y i * a i q) = ∑ i, w i * a i q) ∧ (∑ i, w i * g i) ≤ ∑ i, y i * g i ∧
      (univ.filter fun i => y i ≠ 0).card ≤ Fintype.card C + Fintype.card Q := by
  let v : T → C ⊕ Q → ℝ := fun i j => match j with
    | .inl c => if color i = c then 1 else 0
    | .inr q => a i q
  have hc (r : T → ℝ) (c : C) :
      (∑ i, r i • v i) (.inl c) = ∑ i with color i = c, r i := by
    rw [Finset.sum_apply, sum_filter]
    simp [v]
  have hq (r : T → ℝ) (q : Q) :
      (∑ i, r i • v i) (.inr q) = ∑ i, r i * a i q := by
    rw [Finset.sum_apply]
    rfl
  have hmass (r : T → ℝ) (hr : (∑ i, r i • v i) = 0) : ∑ i, r i = 0 := by
    rw [← sum_fiberwise univ color r]
    exact sum_eq_zero (fun c _ => by rw [← hc, hr]; rfl)
  obtain ⟨y, hy, hwy, heq, hgy, hcard⟩ := sparse_resource_weights v g w hw hmass
  rw [Fintype.card_sum] at hcard
  refine ⟨y, hy, hwy, ?_, ?_, hgy, hcard⟩
  · intro c
    rw [← hc, heq, hc, hone]
  · intro q
    rw [← hq, heq, hq]

omit [Fintype T] in
private theorem color_loss {S : Finset T} {j : T} (hj : j ∈ S) {y : T → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hone : ∑ i ∈ S, y i = 1)
    (z : T → ℝ) (R : ℝ) (hz : ∀ i, |z i| ≤ R) :
    |z j - ∑ i ∈ S, y i * z i| ≤ 2 * R * ((S.card : ℝ) - 1) := by
  have hR := (abs_nonneg (z j)).trans (hz j)
  have hcard : 1 ≤ S.card := card_pos.mpr ⟨j, hj⟩
  have hcard' : (1 : ℝ) ≤ S.card := by exact_mod_cast hcard
  have hdiff (i : T) (hi : i ∈ S) : |z j - z i| ≤ 2 * R * ((S.card : ℝ) - 1) := by
    by_cases heq : i = j
    · rw [heq, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hcard')
    have h2 : 2 ≤ S.card := by
      by_contra! hc
      exact heq (card_le_one.mp (by omega : S.card ≤ 1) _ hi _ hj)
    have h2' : (2 : ℝ) ≤ S.card := by exact_mod_cast h2
    calc
      _ ≤ |z j| + |z i| := abs_sub _ _
      _ ≤ 2 * R := by linarith [hz i, hz j]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  calc
    _ = |∑ i ∈ S, y i * (z j - z i)| := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hone, one_mul]
    _ ≤ ∑ i ∈ S, y i * (2 * R * ((S.card : ℝ) - 1)) := by
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
      intro i hi
      rw [abs_mul, abs_of_nonneg (hy i)]
      exact mul_le_mul_of_nonneg_left (hdiff i hi) (hy i)
    _ = _ := by rw [← sum_mul, hone, one_mul]


/-- Choose one type in the original support for each color. The resource error is at most
`2DR` and the reward loss at most `2DB`. The fibers of `color` specify the types
available to each color. -/
theorem round_colored_resources (color : T → C) (a : T → Q → ℝ) (g w : T → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hone : ∀ c, ∑ i with color i = c, w i = 1)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (ha : ∀ i q, |a i q| ≤ R) (hg : ∀ i, |g i| ≤ B) :
    ∃ f : C → T, (∀ c, color (f c) = c ∧ 0 < w (f c)) ∧
      (∀ q, |(∑ c, a (f c) q) - ∑ i, w i * a i q| ≤ 2 * (Fintype.card Q : ℝ) * R) ∧
      (∑ i, w i * g i) - 2 * (Fintype.card Q : ℝ) * B ≤ ∑ c, g (f c) := by
  classical
  obtain ⟨y, hy, hwy, hyone, heq, hgy, hcard⟩ := sparse_colored_weights color a g w hw hone
  let S := univ.filter fun i => y i ≠ 0
  let F := fun c => S.filter fun i => color i = c
  have hFsum (c : C) : ∑ i ∈ F c, y i = 1 := by
    rw [← hyone c]
    refine sum_subset (filter_subset_filter _ (subset_univ _)) ?_
    intro i hi hni
    by_contra hne
    exact hni (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne⟩, (mem_filter.mp hi).2⟩)
  have hFne (c : C) : ∃ i, i ∈ F c := by
    by_contra! h
    have he : F c = ∅ := eq_empty_iff_forall_notMem.mpr h
    simpa [he] using hFsum c
  choose f hf using hFne
  have hFcard : ∑ c, (F c).card = S.card := by
    simpa [F] using sum_card_fiberwise_eq_card_filter S univ color
  have hexcess : (∑ c, (((F c).card : ℝ) - 1)) ≤ Fintype.card Q := by
    rw [sum_sub_distrib, ← Nat.cast_sum, hFcard, sum_const, card_univ, nsmul_eq_mul,
      mul_one, sub_le_iff_le_add']
    exact_mod_cast hcard
  have hloss (z : T → ℝ) (M : ℝ) (hM : 0 ≤ M) (hz : ∀ i, |z i| ≤ M) :
      |(∑ c, z (f c)) - ∑ i, y i * z i| ≤ 2 * (Fintype.card Q : ℝ) * M := by
    have hyz : ∑ c, ∑ i ∈ F c, y i * z i = ∑ i, y i * z i := by
      unfold F
      rw [sum_fiberwise]
      refine sum_subset (subset_univ _) ?_
      intro i _ hnot
      have hzero : y i = 0 := by simpa [S] using hnot
      simp [hzero]
    rw [← hyz, ← sum_sub_distrib]
    calc
      _ ≤ ∑ c, 2 * M * (((F c).card : ℝ) - 1) :=
        le_trans (abs_sum_le_sum_abs _ _)
          (sum_le_sum (fun c _ => color_loss (hf c) hy (hFsum c) z M hz))
      _ ≤ _ := by
        rw [← mul_sum, mul_right_comm 2 (Fintype.card Q : ℝ)]
        exact mul_le_mul_of_nonneg_left hexcess (by positivity)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨hi, hcol⟩ := mem_filter.mp (hf c)
    exact ⟨hcol, (hw _).lt_of_ne (Ne.symm (mt (hwy _) (mem_filter.mp hi).2))⟩
  · intro q
    rw [← heq q]
    exact hloss (fun i => a i q) R hR (fun i => ha i q)
  · have h := (abs_le.mp (hloss g B hB hg)).1
    linarith

end Colored

end LargeKT

