module

public import LargeKT.Dichotomy
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Characteristic functions of the finite canonical models. -/

@[expose] public section

open Filter Topology Finset MeasureTheory

namespace LargeKT

noncomputable section

/-- The centered Gaussian component, compensated internal jumps of rate `1/t`,
and the independent external negative Poisson component. -/
def poissonCharacteristic (N t : ℕ) (w : ℕ → ℝ) (σ r u : ℝ) : ℂ :=
  Complex.exp (-(σ : ℂ)^2 * (u : ℂ)^2 / 2 +
    (∑ i ∈ range N, (Complex.exp ((w i : ℂ) * u * Complex.I) - 1 -
      (w i : ℂ) * u * Complex.I)) / (t : ℂ) +
    ((-Real.log (1 - Real.exp (-1)) : ℝ) : ℂ) * (Complex.exp (-(r : ℂ) * u * Complex.I) - 1))

def ScalarCharacteristicApproximation : Prop :=
  ∀ (k t n : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (σ r h : ℕ → ℝ),
    Tendsto k atTop atTop → Tendsto t atTop atTop →
    (∀ j, k j * t j ≤ n j) →
    Tendsto (fun j => ((n j - k j * t j : ℕ) : ℝ) / t j)
      atTop (𝓝 (-Real.log (1 - Real.exp (-1)))) →
    SparseWindows k t w →
    (∀ j, NormalizedEnergy (k j * t j - 1) (t j) (w j) (σ j) (r j)) →
    Tendsto h atTop (𝓝 0) →
    ∃ P : ℕ → ProbabilityMeasure ℝ,
      (∀ u : ℝ, Tendsto (fun j => charFun (P j : Measure ℝ) u -
        poissonCharacteristic (k j * t j - 1) (t j) (w j) (σ j) (r j) u) atTop (𝓝 0)) ∧
      ∀ᶠ j in atTop, av (slice (n j) (k j)) (fun E =>
        success (σ j) (rowScore (k j * t j - 1) (t j) (w j) (r j) E + h j)) =
        (P j : Measure ℝ).real (Set.Ici 0)

end

end LargeKT
