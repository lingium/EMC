module

public import Common.MatchingNumber
public import FixK.FixedRank
public import FixT.Induction
public import LargeKT.Ordinary

/-!
# The Erdős matching conjecture for large k + t

The three input bounds are uniform in the size of the vertex set.
Only finitely many ranks and matching sizes fall below the joint threshold.
-/

open Finset

namespace EMC

/-- A single threshold on the sum covers both strips and the large-parameter range. -/
private theorem large_sum :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k t n : ℕ, 2 ≤ k → 2 ≤ t → K ≤ k + t → k * t ≤ n →
      LargeKT.EMC n k t := by
  obtain ⟨M, hM, large⟩ := LargeKT.existence
  choose T _ fixedRank using FixK.fixed_rank
  choose B _ fixedSize using FixT.fixed_strip
  let rankCut := fun k => if hk : 2 ≤ k then k + T k hk else 0
  let sizeCut := fun t => if ht : 2 ≤ t then B t ht + t else 0
  let K := max M (max ((range M).sup rankCut) ((range M).sup sizeCut))
  refine ⟨K, hM.trans (le_max_left ..), ?_⟩
  intro k t n hk ht hsum hn
  by_cases h : k < M
  · have hle : rankCut k ≤ K :=
      (le_sup (f := rankCut) (mem_range.mpr h)).trans
        ((le_max_left ..).trans (le_max_right ..))
    have hkt : k + T k hk ≤ k + t := by
      simpa only [rankCut, dite_eq_left hk] using hle.trans hsum
    exact fixedRank k hk t n (Nat.le_of_add_le_add_left hkt) hn
  by_cases g : t < M
  · have hle : sizeCut t ≤ K :=
      (le_sup (f := sizeCut) (mem_range.mpr g)).trans
        ((le_max_right ..).trans (le_max_right ..))
    have hkt : B t ht + t ≤ k + t := by
      simpa only [sizeCut, dite_eq_left ht] using hle.trans hsum
    exact fixedSize t ht k n (Nat.le_of_add_le_add_right hkt) ((Nat.sub_le ..).trans hn)
  exact large k t n (le_of_not_gt h) (le_of_not_gt g) hn

/-- There is an absolute threshold for the sum of the uniformity and the
forbidden matching size. The vertices are 1 through n. A matching is a
subfamily M whose distinct members are pairwise disjoint. -/
public theorem erdos_matching :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k t n : ℕ, 2 ≤ k → 2 ≤ t → K ≤ k + t → k * t ≤ n →
      ∀ F : Finset (Finset ℕ), F ⊆ (Icc 1 n).powersetCard k →
        (∀ M ⊆ F, (M : Set (Finset ℕ)).PairwiseDisjoint id → #M < t) →
        #F ≤ max ((k * t - 1).choose k) (n.choose k - (n - t + 1).choose k) := by
  obtain ⟨K, hK, bound⟩ := large_sum
  refine ⟨K, hK, ?_⟩
  intro k t n hk ht hsum hn F hf hm
  have htn := (Nat.le_mul_of_pos_left t (by omega : 0 < k)).trans hn
  rw [show n - t + 1 = n - (t - 1) by omega]
  exact (bound k t n hk ht hsum hn).on_ground (by omega) (by omega)
    (by rw [Nat.card_Icc]; omega : #(Icc 1 n) = n) hf
    ((LargeKT.matchingNumber_lt_iff (by omega)).mpr hm)

end EMC
