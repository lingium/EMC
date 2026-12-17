module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Separating prices for finitely many types

Combine the resources and reward in a finite-dimensional vector. Separating the
convex hull of these vectors from the lower set of the capacity vector handles
both infeasible resource constraints and insufficient reward. Vertices start at
zero, with prefixes `range x`.
-/

@[expose] public section

open Finset

namespace LargeKT

variable {Q T : Type*} [Fintype Q] [Fintype T]

/-- If the convex hull of the types and the lower set of the capacity vector are disjoint, a
coordinatewise nonnegative vector strictly separates them. -/
theorem finite_type_separation (v : T → Q → ℝ) (b : Q → ℝ)
    (hinfeasible : ∀ y ∈ convexHull ℝ (Set.range v), ¬ y ≤ b) :
    ∃ u : Q → ℝ, (∀ q, 0 ≤ u q) ∧ ∀ τ, ∑ q, u q * b q < ∑ q, u q * v τ q := by
  classical
  have hdis : Disjoint (Set.Iic b) (convexHull ℝ (Set.range v)) :=
    Set.disjoint_left.mpr (fun {y} hy hv => hinfeasible y hv hy)
  obtain ⟨f, A, B, hA, hAB, hB⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic b) isClosed_Iic (convex_convexHull ℝ _) ((Set.finite_range v).isCompact_convexHull ℝ)
    hdis
  let u : Q → ℝ := fun q => f (Pi.single q (1 : ℝ))
  have hb : f b < A := hA b (Set.mem_Iic.mpr le_rfl)
  refine ⟨u, ?_, ?_⟩
  · intro q
    by_contra! hneg
    let r := (f b - A) / u q
    have hr : 0 < r := div_pos_of_neg_of_neg (sub_neg.mpr hb) hneg
    have hx : b - r • Pi.single q (1 : ℝ) ≤ b :=
      sub_le_self _ (smul_nonneg hr.le (Pi.single_nonneg.mpr zero_le_one))
    have hf := hA _ hx
    rw [map_sub, map_smul, smul_eq_mul] at hf
    change f b - ((f b - A) / u q) * u q < A at hf
    rw [div_mul_cancel₀ _ hneg.ne] at hf
    linarith
  · have hsum (x : Q → ℝ) : ∑ q, u q * x q = f x := by
      calc
        _ = ∑ q, f (Pi.single q (x q)) := by
          refine sum_congr rfl ?_
          intro q _
          change f (Pi.single q (1 : ℝ)) * x q = _
          rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
        _ = _ := by rw [← map_sum, univ_sum_single]
    intro τ
    rw [hsum, hsum]
    exact (hb.trans hAB).trans (hB _ (subset_convexHull ℝ _ ⟨τ, rfl⟩))

/-- The extra coordinate `none` stores the negative reward. -/
noncomputable def resourceVector (a : Q → ℝ) (g : ℝ) : Option Q → ℝ
  | some q => a q
  | none => -g

/-- The resource coordinates `u` and the reward coordinate `σ` of the separating prices. -/
theorem resource_separation (a : T → Q → ℝ) (g : T → ℝ) (b : Q → ℝ) (G : ℝ)
    (hinfeasible : ∀ y ∈ convexHull ℝ (Set.range fun τ => resourceVector (a τ) (g τ)),
      ¬ y ≤ resourceVector b G) :
    ∃ (u : Q → ℝ) (σ : ℝ), (∀ q, 0 ≤ u q) ∧ 0 ≤ σ ∧
      ∀ τ, (∑ q, u q * b q) - σ * G < (∑ q, u q * a τ q) - σ * g τ := by
  obtain ⟨p, hp, hsep⟩ := finite_type_separation _ _ hinfeasible
  refine ⟨fun q => p (some q), p none, fun q => hp (some q), hp none, ?_⟩
  intro τ
  specialize hsep τ
  simp only [Fintype.sum_option, resourceVector, mul_neg] at hsep
  linarith


/-- The price of each vertex is the sum of the multipliers of all prefixes covering it. -/
noncomputable def prefixPrice (x : Q → ℕ) (u : Q → ℝ) (i : ℕ) : ℝ :=
  ∑ q, if i < x q then u q else 0

variable {x : Q → ℕ} {u : Q → ℝ}

theorem prefixPrice_antitone (hu : ∀ q, 0 ≤ u q) : Antitone (prefixPrice x u) := by
  intro i j hij
  refine sum_le_sum ?_
  intro q _
  by_cases h : j < x q
  · simp [h, hij.trans_lt h]
  · simp only [ite_eq_right h]
    split <;> simp [hu]

theorem prefixPrice_eq_zero {N i : ℕ} (hx : ∀ q, x q ≤ N) (hi : N ≤ i) :
    prefixPrice x u i = 0 := by
  exact sum_eq_zero (fun q _ => ite_eq_right (not_lt.mpr ((hx q).trans hi)))

theorem prefixPrice_eq_of_no_cut {i j : ℕ} (hij : i ≤ j)
    (hx : ∀ q, x q ≤ i ∨ j < x q) : prefixPrice x u i = prefixPrice x u j := by
  refine sum_congr rfl ?_
  intro q _
  rcases hx q with h | h
  · simp [not_lt.mpr h, not_lt.mpr (h.trans hij)]
  · simp [h, hij.trans_lt h]

/-- Interchange the order of summation for counts and prices. -/
theorem sum_prefixPrice (x : Q → ℕ) (u : Q → ℝ) (E : Finset ℕ) :
    ∑ i ∈ E, prefixPrice x u i = ∑ q, u q * ((E ∩ range (x q)).card : ℝ) := by
  unfold prefixPrice
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro q _
  have hfilter : E.filter (fun i => i < x q) = E ∩ range (x q) := by
    ext i
    simp
  rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, mul_comm]

theorem sum_prefixPrice_range {N : ℕ} (hx : ∀ q, x q ≤ N) (u : Q → ℝ) :
    ∑ i ∈ range N, prefixPrice x u i = ∑ q, u q * x q := by
  rw [sum_prefixPrice]
  exact sum_congr rfl (fun q _ => by
    rw [inter_eq_right.mpr (range_mono (hx q)), card_range])

/-- Subtract a common term `c q` independent of the type, such as the common rank in a tail
resource. Express separation as a price bound on each type relative to the average price
in the clique. -/
theorem prefixPrice_bound {N t : ℕ} (hx : ∀ q, x q ≤ N)
    (E : Finset ℕ) (c b : Q → ℝ) (σ g G : ℝ)
    (hsep : (∑ q, u q * (b q - c q)) - σ * G <
      (∑ q, u q * (((E ∩ range (x q)).card : ℝ) - c q)) - σ * g) :
    σ * g < (∑ i ∈ E, prefixPrice x u i) - (∑ i ∈ range N, prefixPrice x u i) / t +
      (σ * G + ∑ q, u q * ((x q : ℝ) / t - b q)) := by
  rw [sum_prefixPrice, sum_prefixPrice_range hx]
  simp only [mul_sub, sum_sub_distrib, div_eq_mul_inv, ← mul_assoc, ← sum_mul] at hsep ⊢
  linarith



/-- Subtract the constant central price `c` from prices within the clique. The error `c / t`
occurs because the clique has one fewer vertex than `kt`. -/
theorem centered_prefixPrice {N t k : ℕ} (ht : 0 < t) (hN : N + 1 = k * t)
    (hx : ∀ q, x q ≤ N) (u : Q → ℝ) (E : Finset ℕ) (hE : E.card = k) (c : ℝ) :
    (∑ i ∈ E, prefixPrice x u i) - (∑ i ∈ range N, prefixPrice x u i) / t =
      (∑ i ∈ range N, (prefixPrice x u i - c) * ((if i ∈ E then 1 else 0) - 1 / t)) -
        c * (E \ range N).card + c / t := by
  have hsum : ∑ i ∈ range N, (prefixPrice x u i - c) * (if i ∈ E then 1 else 0) =
      (∑ i ∈ E, prefixPrice x u i) - ((E ∩ range N).card : ℝ) * c := by
    have heq : ∑ i ∈ E ∩ range N, prefixPrice x u i = ∑ i ∈ E, prefixPrice x u i := by
      refine sum_subset inter_subset_left ?_
      intro i hi hnot
      have hni : i ∉ range N := fun h => hnot (mem_inter.mpr ⟨hi, h⟩)
      exact prefixPrice_eq_zero hx (not_lt.mp (mt mem_range.mpr hni))
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, inter_comm (range N),
      sum_sub_distrib, heq, sum_const, nsmul_eq_mul]
  have hcard : ((E ∩ range N).card : ℝ) + (E \ range N).card = k := by
    exact_mod_cast (card_inter_add_card_sdiff E (range N)).trans hE
  have hN' : (N : ℝ) + 1 = k * (t : ℝ) := by exact_mod_cast hN
  have ht' : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  simp only [mul_sub, sum_sub_distrib, hsum, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
  rw [eq_sub_of_add_eq hN', eq_sub_of_add_eq hcard]
  field_simp
  ring

end LargeKT

