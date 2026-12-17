module

public import FixT.Three
public import FixT.HeavyCombine
public import FixT.StrongLoss

/-! Closing the induction for all matching sizes. -/

@[expose] public section
namespace FixT

theorem upper_step {s : ℕ} (hs : 3 ≤ s) (hu : Upper s) : Upper (s+1) := by
  by_contra h
  obtain ⟨b,hb⟩ := heavy_witness hs hu h
  obtain ⟨k,_⟩ := hb.peak hs
  obtain ⟨ha,ha',_⟩ := Heavy.peak_bounds hs hu hb k
  exact Heavy.combine hs hu hb k (Heavy.strong_loss hs hu hb.mass k ha ha')

theorem extension_induction (t : ℕ) (ht : 3 ≤ t) : Upper t ∧ Stable t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨Three.upper, Three.stable⟩
  | succ s hs ih =>
    have hu := upper_step hs ih.1
    exact ⟨hu,stable_step hs ih.1 hu⟩

theorem extension (t : ℕ) (ht : 3 ≤ t) : Extension t :=
  extension_of_upper_stable (extension_induction t ht).1 (extension_induction t ht).2

theorem fixed_strip (t : ℕ) (ht : 2 ≤ t) : Strip t := by
  rcases ht.eq_or_lt with h|h
  · subst t; exact strip_two
  exact strip_of_extension h (extension t h)

end FixT
