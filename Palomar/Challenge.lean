module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The Erdős matching conjecture for large k + t

For every k-uniform family on [n] without a matching of size t, the two
candidate sizes count the k-sets inside a fixed set of kt − 1 vertices
and the k-sets meeting a fixed set of t − 1 vertices. Their maximum bounds
the family size whenever k + t is sufficiently large and n ≥ kt.
-/

open Finset

namespace EMC

/-- There is an absolute threshold for the sum of the uniformity and the
forbidden matching size. The vertices are 1 through n. A matching is a
subfamily M whose distinct members are pairwise disjoint. -/
public theorem erdos_matching :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ k t n : ℕ, 2 ≤ k → 2 ≤ t → K ≤ k + t → k * t ≤ n →
      ∀ F : Finset (Finset ℕ), F ⊆ (Icc 1 n).powersetCard k →
        (∀ M ⊆ F, (M : Set (Finset ℕ)).PairwiseDisjoint id → #M < t) →
        #F ≤ max ((k * t - 1).choose k) (n.choose k - (n - t + 1).choose k) := by
  sorry

end EMC
