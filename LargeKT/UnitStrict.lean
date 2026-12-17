module

public import LargeKT.ContactODE
public import LargeKT.ContactSecond
public import LargeKT.PositiveLoss

/-!
# Strict unit negative endpoint

The minimizing law gives actual contact windows. Its strict negative first moment,
second moment and positive-side loss yield the bounded comparison function,
contradicting the differential inequality from the same law.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace LargeKT.Canonical

open Barrier

theorem no_contact_minimizer (m : Minimizer) : False := by
  obtain ⟨c⟩ := contact_exists m
  obtain ⟨X,hX⟩ := internal_law m.η
  let v := totalVar c.R
  let w := positiveWindow m.P c.ρ c.ρ
  let F := failure c.Y
  have hv : 0 < v := c.R_pos
  have hF : 0 < F := c.stationary.fail
  have hw : c.ρ ≤ w := c.positive_window c.pos.le le_rfl
  have hsec : (v + intensity*c.ρ*(1+w))^2 ≤ v + c.ρ*v +
      intensity*c.ρ*(v + intensity*c.ρ*(1+w)) + intensity*c.ρ^2*(1+w) := c.second
  have hm := contact_mean_bound c.pos hv (b := v) le_rfl hw hsec
  have hact : ∀ᵐ z ∂(c.R : Measure ℝ), -c.ρ ≤ z := c.actual_gains.mono fun _ h => h.1
  obtain ⟨hscale,hcost⟩ := positive_loss_estimates m c hX (c.scaled_internal hX)
    hact c.R_pos c.mean_identity
  have hrv : c.ρ ≤ 0.625 * Real.sqrt v := scale_bound c.pos hv hscale
  have hΛ : Real.exp 1 - 1 ≤ (1-F)/F := by
    have hq : F ≤ Real.exp (-1) := c.fail_eq.trans_le m.upper
    have hh := one_div_le_one_div_of_le hF hq
    rw [Real.exp_neg, one_div, inv_inv] at hh
    rw [sub_div, div_self hF.ne']
    exact sub_le_sub hh le_rfl
  have hc : 0.5 * Real.sqrt v ≤ intensity * ((1-F)/F-w) := by
    refine positive_loss_bound c.pos hv hrv ?_
    unfold F
    rw [c.fail_eq]
    exact hcost (by change c.ρ ≤ 0.64 * Real.sqrt v; linarith [Real.sqrt_nonneg v])
  exact c.stationary.no_barrier c.external_window
    (exists_barrier hΛ c.pos hv hrv (negativeVar_nonneg c.R) (negativeVar_le c.R) hw hm hc)

/-- Strict probability bound for every nonzero canonical model with a unit external jump. -/
theorem unit_strict : UnitStrict := by
  by_contra h
  obtain ⟨m⟩ := minimum_of_not_unit_strict zero_equality h
  exact no_contact_minimizer m

theorem scalar_stability (h : ScalarCharacteristicApproximation) : ScalarStability :=
  scalar_stability_of_characteristic zero_equality unit_strict h

end LargeKT.Canonical

