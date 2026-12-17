module

public import LargeKT.Drift

/-! Local Gaussian bridge for the existence argument.

A single Bernoulli process with parameter k/M is corrected to every required
rank r. This permits unit covariance weights in the common comparison. -/

@[expose] public section

open Finset

namespace LargeKT

open Bridge

theorem local_bridge : LocalBridge := by
  intro ε hε hε'
  have hp := massBound_pos
  let C := (4 + 10^9 * massBound) / ε + 10
  have hc : 10 ≤ C := le_add_of_nonneg_left (by positivity)
  have hc' : 0 < C := by linarith
  have he : (4 + 10^9 * massBound) / C ≤ ε := by
    rw [div_le_iff₀ hc', mul_comm ε, ← div_le_iff₀ hε]
    exact le_add_of_nonneg_right (by norm_num)
  obtain ⟨J, hJ⟩ := small_tail (by positivity :
    0 < ε^2 / (2 * (4 * 10^7 * C)^2))
  have hx := root_pos J
  refine ⟨allowance C J, by unfold allowance; positivity, ?_⟩
  intro R
  obtain ⟨K, hK⟩ := exists_nat_gt ((C^4)^2 + (2*(R:ℝ))^2)
  refine ⟨K, ?_⟩
  intro a M k hk hM
  have hkr : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hkl : (C^4)^2 ≤ k := by linarith [sq_nonneg (2*(R:ℝ))]
  obtain ⟨m, h⟩ := choose_mesh hM hc hkl
  have hr : (R : ℝ) ≤ deviationBudget C k / 2 := by
    have h₁ : 2*(R:ℝ) ≤ Real.sqrt k :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith [sq_nonneg (C^4)])
    have h₂ := le_mul_of_one_le_left (Real.sqrt_nonneg (k:ℝ)) (by linarith : 1 ≤ C)
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by
      unfold deviationBudget; linarith)
  obtain ⟨h₁, h₂⟩ := h.total_loss (he.trans (by linarith))
  exact (mesh M h.length).toBridgeData a R h.rank hM h.deviation_pos h.deviation_le hr
    (fun i => (h.cap i).1) (fun i => (h.cap i).2) h₁
    (fun i => h.error_covered i J) (h.adjustment_norm hε (hJ m)) (h₂.trans he)

end LargeKT
