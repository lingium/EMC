module

public import LargeKT.RankSampling

/-!
# Conditional first moment for sampling without replacement

The identity is stated after testing against any function of the exposed
coordinates. Every unexposed coordinate has the same weighted marginal, by
one transposition. The sum of all centred coordinates vanishes on a slice.
-/

@[expose] public section

open Finset LargeKT LargeKT.Bridge

namespace FixT

noncomputable section

variable {n l i j : ℕ} {U V : Edge} {f : Edge → ℝ}

private def marginal (n l : ℕ) (f : Edge → ℝ) (i : ℕ) : ℝ :=
  ∑ E ∈ slice n l, f E * ((if i ∈ E then 1 else 0) - (l : ℝ) / n)

private theorem marginal_eq
    (hf : ∀ A ∈ slice n l, ∀ B ∈ slice n l, A ∩ U = B ∩ U → f A = f B)
    (hi : i ∈ range n \ U) (hj : j ∈ range n \ U) :
    marginal n l f i = marginal n l f j := by
  let σ := (Equiv.swap i j).toEmbedding
  have hmem (A : Edge) (ha : A ∈ slice n l) : A.map σ ∈ slice n l := by
    obtain ⟨hs, hc⟩ := mem_slice.mp ha
    exact mem_slice.mpr ⟨(map_subset_map.mpr hs).trans_eq
      (ground_swap (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1), by rw [card_map, hc]⟩
  have hinv (A : Edge) : (A.map σ).map σ = A := by
    ext x
    simp [σ, mem_map_equiv]
  unfold marginal
  refine sum_bij' (fun A _ => A.map σ) (fun A _ => A.map σ) hmem hmem
    (fun A _ => hinv A) (fun A _ => hinv A) ?_
  intro A ha
  have he : A ∩ U = A.map σ ∩ U := by
    ext x
    by_cases hx : x ∈ U
    · have hxi := ne_of_mem_of_not_mem hx (mem_sdiff.mp hi).2
      have hxj := ne_of_mem_of_not_mem hx (mem_sdiff.mp hj).2
      simp [σ, mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hxi hxj]
    · simp [hx]
  rw [hf _ ha _ (hmem _ ha) he]
  simp [σ, mem_map_equiv]

private theorem sum_marginal (n l : ℕ) (f : Edge → ℝ) (V : Edge) :
    ∑ i ∈ V, marginal n l f i = ∑ E ∈ slice n l, f E * fluct n V E := by
  unfold marginal
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro E he
  rw [← mul_sum, sum_sub_distrib, sum_boole, filter_mem_eq_inter, inter_comm V E,
    sum_const, nsmul_eq_mul, fluct, (mem_slice.mp he).2, mul_comm (#V : ℝ)]

/-- The centred terminal count tested against past information. The cardinality
factors clear the denominators of the sampling-without-replacement martingale. -/
theorem fluct_pairing (hn : 0 < n) (hu : U ⊆ V) (hv : V ⊆ range n)
    (hf : ∀ A ∈ slice n l, ∀ B ∈ slice n l, A ∩ U = B ∩ U → f A = f B) :
    ((n : ℝ) - #U) * (∑ E ∈ slice n l, f E * fluct n V E) =
      ((n : ℝ) - #V) * (∑ E ∈ slice n l, f E * fluct n U E) := by
  let N := range n
  let g := marginal n l f
  have hp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have htot : ∑ i ∈ N, g i = 0 := by
    rw [show (∑ i ∈ N, g i) = _ from sum_marginal n l f N]
    apply sum_eq_zero
    intro E he
    rw [fluct, inter_eq_left.mpr (mem_slice.mp he).1, card_range,
      div_mul_cancel₀ _ hp, sub_self, mul_zero]
  have hconst : (#(N \ U) : ℝ) * (∑ j ∈ N \ V, g j) =
      (#(N \ V) : ℝ) * (∑ i ∈ N \ U, g i) := by
    have he : (∑ _i ∈ N \ U, ∑ j ∈ N \ V, g j) =
        ∑ i ∈ N \ U, ∑ _j ∈ N \ V, g i := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      exact marginal_eq hf (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
        fun h => (mem_sdiff.mp hj).2 (hu h)⟩) hi
    simpa only [sum_const, nsmul_eq_mul, ← mul_sum] using he
  have hN : U ⊆ N := hu.trans hv
  have he (W : Edge) (hw : W ⊆ N) :
      ∑ i ∈ N \ W, g i = -(∑ E ∈ slice n l, f E * fluct n W E) := by
    rw [← sum_marginal, eq_neg_iff_add_eq_zero, sum_sdiff hw, htot]
  rw [he U hN, he V hv, card_sdiff_of_subset hN, card_sdiff_of_subset hv,
    Nat.cast_sub (card_le_card hN), Nat.cast_sub (card_le_card hv), card_range,
    mul_neg, mul_neg, neg_inj] at hconst
  exact hconst

end
end FixT
