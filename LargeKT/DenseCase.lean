module

public import LargeKT.PointLoss
public import LargeKT.NearClique

/-! An induction invariant for dense homogeneous completion. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

/-- Hitting a vertex with high missing degree decreases the first term.
The square-root allowance absorbs the errors when the ground set is halved. -/
structure DenseCase (s : ℕ) where
  k : ℕ
  n : ℕ
  Q : Edge
  F : Family
  hk : 3 ≤ k
  hs : 1 ≤ s
  size : #Q = k*s
  ground : Q ⊆ range n
  uniform : F ⊆ slice n k
  shifted : Shifted F
  free : ¬ HasMatching (Q.powersetCard k ∩ F) s
  small : Real.sqrt (density Q k (slice n k \ F)) ≤ 1 / 10^45 + 1 / (2 * Real.sqrt s)
  links : ∀ i ∈ Q, pointDensity Q k (slice n k \ F) i +
    10^35 * density Q k (slice n k \ F) ≤ 99/100

variable {s : ℕ}

namespace DenseCase

abbrev D (b : DenseCase s) := slice b.n b.k \ b.F
def β (b : DenseCase s) : ℝ := density b.Q b.k b.D

theorem lower (b : DenseCase s) : 1 / (s : ℝ) ≤ b.β := by
  have h := missing_density (k := b.k) (Q := b.Q) b.size.ge b.free
  rw [sdiff_inter_self_left] at h
  have hr : b.Q.powersetCard b.k ⊆ slice b.n b.k := powersetCard_mono b.ground
  have hk : b.k ≤ #b.Q := by rw [b.size]; exact Nat.le_mul_of_pos_right _ b.hs
  rw [β, density, mass, D, ← inter_sdiff_assoc, inter_eq_left.mpr hr, card_powersetCard,
    div_le_div_iff₀ (Nat.cast_pos.mpr b.hs) (Nat.cast_pos.mpr (Nat.choose_pos hk)),
    one_mul, mul_comm]
  exact_mod_cast h

theorem pos (b : DenseCase s) : 0 < b.β :=
  (one_div_pos.mpr (Nat.cast_pos.mpr b.hs)).trans_le b.lower

theorem tiny (b : DenseCase s) : b.β ≤ 1 / 10^88 := by
  have hp : (0 : ℝ) < s := Nat.cast_pos.mpr b.hs
  have h1 := Real.sqrt_le_sqrt b.lower
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at h1
  have h2 : Real.sqrt b.β ≤ 1 / 10^45 + 1 / (2 * Real.sqrt s) := b.small
  rw [div_mul_eq_div_div_swap] at h2
  have h3 : Real.sqrt b.β ≤ 2 / 10^45 := by linarith
  nlinarith [Real.sq_sqrt b.pos.le, Real.sqrt_nonneg b.β]

theorem large (b : DenseCase s) : 10^88 ≤ s := by
  have h := b.lower.trans b.tiny
  have ht : (0 : ℝ) < s := Nat.cast_pos.mpr b.hs
  rw [div_le_div_iff₀ ht (by norm_num), one_mul, one_mul] at h
  exact_mod_cast h

end DenseCase

end

end LargeKT
