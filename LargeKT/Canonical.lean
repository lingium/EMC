module

public import LargeKT.CanonicalScale

/-!
# Canonical compactness and the two limiting phases

Two probabilistic statements treat the unit-energy boundary without negative jumps
and the negative-jump boundary with fixed external intensity. The input laws need
only approximate the characteristic functions. Infinite divisibility of the input
laws is unnecessary.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace LargeKT

noncomputable section

namespace Canonical

/-- The failure probability and equality cases at unit energy without negative jumps. -/
def ZeroEquality : Prop :=
  ∀ (η : EnergyMeasure) (P : ProbabilityMeasure ℝ), Supported η 0 → energy η = 1 →
    Law η 0 P → Real.exp (-1) ≤ failure P ∧
      (failure P = Real.exp (-1) → η = atom (coord 1))

/-- When the external Poisson jump is minus one, positive internal energy gives a strict
lower bound on failure. -/
def UnitStrict : Prop :=
  ∀ (η : EnergyMeasure) (P : ProbabilityMeasure ℝ), Supported η 1 → 0 < energy η →
    Law η 1 P → Real.exp (-1) < failure P

theorem strict_of_positive_scale (hstrict : UnitStrict) {η : EnergyMeasure}
    {P : ProbabilityMeasure ℝ} {r : ℝ} (hr : 0 < r) (hs : Supported η r) (hη : 0 < energy η)
    (hP : Law η r P) : Real.exp (-1) < failure P := by
  have h₁ := supported_scaled hr hs
  have h₂ := law_scaled hr hP
  rw [div_self hr.ne'] at h₁ h₂
  simpa only [failure_scaled P hr] using hstrict _ _ h₁ (scaled_pos hr hη) h₂

@[simp] theorem unitLoss_unit : unitLoss (atom (coord 1)) = 0 := by
  rw [unitLoss, atom, FiniteMeasure.toMeasure_mk, integral_dirac, gapTest_coord]
  simp [unitTest]

theorem two_phases (hzero : ZeroEquality) (hstrict : UnitStrict)
    {η : ℕ → EnergyMeasure} {r : ℕ → ℝ} {P : ℕ → ProbabilityMeasure ℝ}
    (hs : ∀ j, Supported (η j) (r j))
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1)
    (he : ∀ j, energy (η j) ≤ 1)
    (hboundary : ∀ j, r j = 1 ∨ energy (η j) = 1)
    (hc : ∀ u : ℝ, Tendsto (fun j => charFun (P j : Measure ℝ) u -
      characteristic (η j) (r j) u) atTop (𝓝 0))
    (hf : ∀ a > Real.exp (-1), ∀ᶠ j in atTop, failure (P j) < a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((Tendsto (r ∘ φ) atTop (𝓝 1) ∧ Tendsto (fun j => energy (η (φ j))) atTop (𝓝 0)) ∨
       (Tendsto (r ∘ φ) atTop (𝓝 0) ∧ Tendsto (fun j => unitLoss (η (φ j))) atTop (𝓝 0))) := by
  obtain ⟨R, hR, φ, hφ, hRlim⟩ := isCompact_Icc.tendsto_subseq
    (x := r) (fun j => Set.mem_Icc.mpr (hr j))
  obtain ⟨ν, ψ, hψ, hν⟩ := energy_subsequence (η := η ∘ φ) (fun j => he (φ j))
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have hη : Tendsto (η ∘ θ) atTop (𝓝 ν) := hν
  have hR' : Tendsto (r ∘ θ) atTop (𝓝 R) := hRlim.comp hψ.tendsto_atTop
  have hs' := supported_limit hη hR' (fun j => hs (θ j))
  obtain ⟨P₀, hP₀, hweak⟩ := law_limit (P := P ∘ θ) hη hR'
    (fun u => (hc u).comp hθ.tendsto_atTop)
  have hfail := failure_le_of_tendsto hweak (fun a ha => hθ.tendsto_atTop.eventually (hf a ha))
  have he' : Tendsto (fun j => energy (η (θ j))) atTop (𝓝 (energy ν)) := tendsto_energy hη
  refine ⟨θ, hθ, ?_⟩
  rcases hR.1.eq_or_lt with hz | hpos
  · right
    subst R
    have hen : energy ν = 1 := by
      apply tendsto_nhds_unique he'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hR'.eventually_lt_const zero_lt_one] with j hj
      exact ((hboundary (θ j)).resolve_left hj.ne).symm
    obtain ⟨hl, hclass⟩ := hzero ν P₀ hs' hen hP₀
    have heq := hclass (le_antisymm hfail hl)
    have hu := tendsto_unitLoss hη
    rw [heq, unitLoss_unit] at hu
    exact ⟨hR', hu⟩
  · left
    have hen : energy ν = 0 := by
      by_contra hne
      have hpos' := (energy_nonneg ν).lt_of_ne (Ne.symm hne)
      exact hfail.not_gt (strict_of_positive_scale hstrict hpos hs' hpos' hP₀)
    rw [hen] at he'
    refine ⟨tendsto_const_nhds.congr' ?_, he'⟩
    filter_upwards [he'.eventually_lt_const zero_lt_one] with j hj
    exact ((hboundary (θ j)).resolve_right hj.ne).symm

end Canonical

open Canonical

/-- Characteristic function comparison on the actual slices and the two individual model
results imply scalar stability. -/
theorem scalar_stability_of_characteristic (hzero : Canonical.ZeroEquality)
    (hstrict : Canonical.UnitStrict) (happrox : ScalarCharacteristicApproximation) :
    ScalarStability := by
  intro k t n w σ r h hk ht hn ha hw hnorm hh hsuccess
  obtain ⟨P, hchar, hmass⟩ := happrox k t n w σ r h hk ht hn ha hw hnorm hh
  let η := fun j => finiteEnergy (k j * t j - 1) (t j) (w j) (σ j)
  have hs (j : ℕ) : Supported (η j) (r j) := supported_finite (hnorm j)
  have he (j : ℕ) : energy (η j) ≤ 1 := (energy_finite ..).trans_le (hnorm j).budget
  have hb (j : ℕ) : r j = 1 ∨ energy (η j) = 1 :=
    (hnorm j).boundary.imp_right (fun hj => (energy_finite ..).trans hj)
  have hc (u : ℝ) : Tendsto (fun j => charFun (P j : Measure ℝ) u -
      characteristic (η j) (r j) u) atTop (𝓝 0) := by
    simpa only [η, characteristic_finite] using hchar u
  have hf (a : ℝ) (ha : Real.exp (-1) < a) : ∀ᶠ j in atTop, failure (P j) < a := by
    filter_upwards [hmass, hsuccess (1 - a) (by linarith)] with j hp hj
    rw [hp, ← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ] at hj
    unfold Canonical.failure
    linarith
  have hph := two_phases hzero hstrict hs
    (fun j => ⟨(hnorm j).external_nonneg, (hnorm j).external_le⟩) he hb hc hf
  simpa only [η, energy_finite, unitLoss_finite] using hph

end

end LargeKT

