module

public import FixK.CliqueCore

/-! Extract enough disjoint exterior edges to pay for the shortage of core vertices. -/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK.CliqueInput

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]
  {C : Finset ι} {V Q : Finset α} {H : Finset (Finset (ι ⊕ α))}
  {k t n m A β p : ℕ} (b : CliqueInput C V Q H k t n m A β p)

include b

theorem card_lower : t * (k*t-1).choose k < #H := by
  have heq : ∑ i ∈ C, degree H (.inl i) = #H := by
    let Y := C.image (Sum.inl : ι → ι ⊕ α)
    have hY (e) (he : e ∈ H) : #(Y ∩ e) = 1 := by
      rw [inter_comm]
      exact one_color e (b.ground he)
    calc
      _ = ∑ v ∈ Y, degree H v := (sum_image Sum.inl_injective.injOn).symm
      _ = ∑ e ∈ H, #(Y ∩ e) := by
        simp only [degree, card_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        rw [← card_filter, filter_mem_eq_inter]
      _ = _ := by rw [sum_congr rfl hY]; simp
  have hC : C.Nonempty := card_pos.mp (b.colors.symm ▸ b.positive.2.2.2.2)
  have hs := sum_lt_sum_of_nonempty hC b.rows
  rwa [heq, sum_const, smul_eq_mul, b.colors] at hs

theorem exterior_many {l : ℕ} (hl : #(core V H A) + l = k*t-1) :
    l*(A+β) < #(H \ allRows C (core V H A) k) := by
  let U := core V H A
  have hu : k*t ≤ #U + m := b.core_large
  have hk := b.rank
  have hx : k*(t-m) ≤ #U := by
    rw [Nat.mul_sub]
    have := Nat.le_mul_of_pos_left m hk
    omega
  have hstep : A+β ≤ t * (#U).choose (k-1) := by
    apply b.separation.trans
    rw [← balanced_degree hk b.positive.2.2.2.1]
    exact Nat.mul_le_mul (Nat.sub_le ..) (Nat.choose_le_choose _ (by omega))
  have hdiff := choose_difference_lower #U l (k-1)
  change #U + l = k*t-1 at hl
  rw [Nat.sub_add_cancel hk, hl] at hdiff
  have hinc := Nat.choose_le_choose k (show #U ≤ k*t-1 by omega)
  have hcmp := Nat.mul_le_mul_left t (show l * (#U).choose (k-1) + (#U).choose k ≤
    (k*t-1).choose k by omega)
  rw [Nat.mul_add, mul_left_comm t l] at hcmp
  have hs := card_le_card_sdiff_add_card (s := H) (t := allRows C U k)
  rw [allRows_size, b.colors] at hs
  exact (Nat.mul_le_mul_left l hstep).trans_lt
    (lt_of_add_lt_add_right ((hcmp.trans_lt b.card_lower).trans_le hs))

theorem exterior_codegree :
    CodegreesAtMost (C.image Sum.inl ∪ V.image Sum.inr)
      (H \ allRows C (core V H A) k) ((n+t)^(k-1)) := by
  refine CodegreesAtMost.mono ?_ (sdiff_subset.trans b.ground)
  intro v hv w hw hne
  have h := codegree_le_choose (allRows_ground (k := k) (C := C) (V := V))
    allRows_uniform hv hw hne
  rw [card_union_of_disjoint (disjoint_ground ..), card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective, b.colors, b.vertices,
    show k+1-2 = k-1 by omega] at h
  exact h.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))

/-- Choose precisely the number of exterior edges needed. -/
theorem exterior_matching :
    ∃ M ⊆ H \ allRows C (core V H A) k, IsMatching M ∧ #M = k*t - #(core V H A) := by
  let P := H \ allRows C (core V H A) k
  let l := k*t - #(core V H A)
  by_cases h : l = 0
  · exact ⟨∅, empty_subset _, by simp [IsMatching, Set.Pairwise], h.symm⟩
  let a := l-1
  have heq : #(core V H A) + a = k*t-1 := by unfold a l at *; omega
  have hlt : a ≤ m := by
    have := b.core_large
    unfold a l
    omega
  have hν : ¬ MatchingNumberAtMost a P := by
    intro hν
    have hsub : P ⊆ allRows C V k := sdiff_subset.trans b.ground
    have hh := augmentation_bound (Nat.succ_pos k)
      (fun e he => allRows_ground e (hsub he)) (allRows_uniform.mono hsub)
      hν (fun _ hx => b.exterior_degree hx) b.exterior_codegree
    apply (b.exterior_many heq).not_ge
    refine hh.trans ?_
    rw [mul_add]
    apply Nat.add_le_add_left
    calc
      _ = a*((k+1)^2*a*(n+t)^(k-1)) := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ a*β := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlt)).trans
        b.rounding)
  unfold MatchingNumberAtMost at hν
  push Not at hν
  obtain ⟨N, hN, hn, hcard⟩ := hν
  have hl : l ≤ #N := by unfold a at hcard; omega
  obtain ⟨M, hm, hsize⟩ := exists_subset_card_eq hl
  exact ⟨M, hm.trans hN, hn.mono hm, hsize⟩

end FixK.CliqueInput
