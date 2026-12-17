module

public import LargeKT.LossIntegral

/-! The quantitative positive half-axis loss at an actual minimizer. -/

@[expose] public section

open Set MeasureTheory

namespace LargeKT

open Canonical Barrier Halfline

theorem positive_loss_estimates (m : Minimizer) (c : Contact m)
    {X : ProbabilityMeasure ℝ} {R : VarianceMeasure}
    (hX : Law m.η 0 X) (hJ : JumpLaw (dilate X c.ρ) 0 R)
    (hr : ∀ᵐ z ∂(R : Measure ℝ), -c.ρ ≤ z)
    (hv : 0 < (R : Measure ℝ).real univ)
    (hmean : (∫ x in Iio 0, -x ∂(dilate m.P c.ρ : Measure ℝ)) =
      failure m.P * ((R : Measure ℝ).real univ +
        intensity * c.ρ * (1 + positiveWindow m.P c.ρ c.ρ))) :
    let v := (R : Measure ℝ).real univ
    c.ρ / intensity ≤ positiveMean c.ρ v ∧
      (c.ρ ≤ 0.64 * Real.sqrt v →
        (1 - Real.exp (-1)) * v / (positiveMean c.ρ v - 0.168*c.ρ) ≤
          intensity * ((1 - failure m.P) / failure m.P - positiveWindow m.P c.ρ c.ρ)) := by
  obtain ⟨hi, hj, hp, h1, h2, h3⟩ := contact_integrals c hX
  have h := scale_and_loss c.pos hv m.lower m.upper hJ.exp.first hJ.mean
    (negative_part_bound hJ c.pos hr hv) hi hj hp h1 h2 (h3.trans hmean)
  exact ⟨h.1, fun _ => h.2⟩

end LargeKT
