module

public import LargeKT.CanonicalKernel
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Weak compactness of canonical measures and semicontinuity on the strict half-line. -/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

def energy (η : EnergyMeasure) : ℝ := η.mass

def unitLoss (η : EnergyMeasure) : ℝ := ∫ y, gapTest y ∂(η : Measure Coord)

def Supported (η : EnergyMeasure) (r : ℝ) : Prop :=
  ∀ᵐ x ∂(η : Measure Coord), -r * (1 - |x.val|) ≤ x.val

def Law (η : EnergyMeasure) (r : ℝ) (P : ProbabilityMeasure ℝ) : Prop :=
  ∀ u : ℝ, charFun (P : Measure ℝ) u = characteristic η r u

def failure (P : ProbabilityMeasure ℝ) : ℝ := (P : Measure ℝ).real (Iio 0)

theorem energy_nonneg (η : EnergyMeasure) : 0 ≤ energy η := η.mass.property

theorem energy_real (η : EnergyMeasure) : energy η = (η : Measure Coord).real univ := by
  rw [Measure.real, ← η.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
  rfl

theorem tendsto_energy {η : ℕ → EnergyMeasure} {ν : EnergyMeasure}
    (h : Tendsto η atTop (𝓝 ν)) :
    Tendsto (fun j => energy (η j)) atTop (𝓝 (energy ν)) := NNReal.tendsto_coe.mpr h.mass

theorem tendsto_unitLoss {η : ℕ → EnergyMeasure} {ν : EnergyMeasure}
    (h : Tendsto η atTop (𝓝 ν)) :
    Tendsto (fun j => unitLoss (η j)) atTop (𝓝 (unitLoss ν)) := by
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (BoundedContinuousFunction.mkOfCompact ⟨gapTest, gapTest_continuous⟩)

/-- Bounded canonical mass gives a common subsequence along which both the mass and the
normalized probability measures converge, even when the limiting mass is zero. -/
theorem energy_subsequence {η : ℕ → EnergyMeasure} {C : ℝ} (hC : ∀ j, energy (η j) ≤ C) :
    ∃ (ν : EnergyMeasure) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (η ∘ φ) atTop (𝓝 ν) := by
  have : Nonempty Coord := ⟨coord 0⟩
  have hb (j : ℕ) : (η j).mass ∈ Icc (0 : ℝ≥0) C.toNNReal := by
    exact ⟨zero_le, NNReal.coe_le_coe.mp ((hC j).trans (Real.le_coe_toNNReal C))⟩
  obtain ⟨m, _, φ, hφ, hm⟩ := isCompact_Icc.tendsto_subseq hb
  obtain ⟨p, ψ, hψ, hp⟩ := CompactSpace.tendsto_subseq (fun j => (η (φ j)).normalize)
  have hp' := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hp
  refine ⟨m • p.toFiniteMeasure, φ ∘ ψ, hφ.comp hψ, ?_⟩
  apply ((hm.comp hψ.tendsto_atTop).smul hp').congr
  intro j
  exact (η (φ (ψ j))).self_eq_mass_smul_normalize.symm

private def supportTest (r : ℝ) (x : Coord) := max 0 (-r * (1 - |x.val|) - x.val)

private theorem supportTest_continuous (r : ℝ) : Continuous (supportTest r) := by
  unfold supportTest
  fun_prop

theorem supported_limit {η : ℕ → EnergyMeasure} {ν : EnergyMeasure} {r : ℕ → ℝ} {s : ℝ}
    (hη : Tendsto η atTop (𝓝 ν)) (hr : Tendsto r atTop (𝓝 s))
    (hs : ∀ j, Supported (η j) (r j)) : Supported ν s := by
  have hint (μ : EnergyMeasure) : Integrable (supportTest s) (μ : Measure Coord) :=
    (supportTest_continuous s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlim : Tendsto (fun j => ∫ x, supportTest s x ∂(η j : Measure Coord)) atTop
      (𝓝 (∫ x, supportTest s x ∂(ν : Measure Coord))) :=
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hη)
      (BoundedContinuousFunction.mkOfCompact ⟨supportTest s, supportTest_continuous s⟩)
  have hbound (j : ℕ) : ∫ x, supportTest s x ∂(η j : Measure Coord) ≤ energy (η j) * |r j - s| := by
    rw [energy_real, ← smul_eq_mul, ← integral_const]
    apply integral_mono_ae (hint _) (integrable_const _)
    filter_upwards [hs j] with x hx
    have ht : |x.val| ≤ 1 := abs_le.mpr x.property
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (r j - s)) (sub_nonneg.mpr ht)
    have h2 := mul_nonneg (abs_nonneg (r j - s)) (abs_nonneg x.val)
    exact max_le (abs_nonneg _) (by linarith)
  have hzero := le_of_tendsto_of_tendsto' hlim ((tendsto_energy hη).mul (hr.sub_const s).abs) hbound
  simp only [sub_self, abs_zero, mul_zero] at hzero
  have hpos : (0 : Coord → ℝ) ≤ᵐ[ν.toMeasure] supportTest s :=
    Eventually.of_forall fun _ => le_max_left ..
  have heq := (integral_eq_zero_iff_of_nonneg_ae hpos (hint ν)).mp
    (le_antisymm hzero (integral_nonneg_of_ae hpos))
  filter_upwards [heq] with x hx
  exact sub_nonpos.mp ((le_max_right ..).trans_eq hx)

/-- Pointwise approximation of characteristic functions gives a weak limit. Compactness
constructs the limit measure without requiring a probability model for every canonical
measure. -/
theorem law_limit {η : ℕ → EnergyMeasure} {ν : EnergyMeasure} {r : ℕ → ℝ} {s : ℝ}
    {P : ℕ → ProbabilityMeasure ℝ}
    (hη : Tendsto η atTop (𝓝 ν)) (hr : Tendsto r atTop (𝓝 s))
    (hc : ∀ u : ℝ, Tendsto (fun j => charFun (P j : Measure ℝ) u -
      characteristic (η j) (r j) u) atTop (𝓝 0)) :
    ∃ P₀ : ProbabilityMeasure ℝ, Law ν s P₀ ∧ Tendsto P atTop (𝓝 P₀) := by
  have hcf (u : ℝ) : Tendsto (fun j => charFun (P j : Measure ℝ) u) atTop
      (𝓝 (characteristic ν s u)) := by
    simpa only [sub_add_cancel, zero_add] using (hc u).add (characteristic_tendsto hη hr u)
  have ht := isTightMeasureSet_of_tendsto_charFun (μ := fun j => (P j : Measure ℝ))
    (continuous_characteristic ν s).continuousAt hcf
  have hcompact : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht using 1
    ext μ
    simp
  obtain ⟨P₀, _, φ, hφ, hsub⟩ := hcompact.tendsto_subseq (x := P) (fun j => subset_closure (mem_range_self j))
  have hchar := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hsub
  have hlaw : Law ν s P₀ := fun u => tendsto_nhds_unique (hchar u) ((hcf u).comp hφ.tendsto_atTop)
  refine ⟨P₀, hlaw, ProbabilityMeasure.tendsto_of_tendsto_charFun (fun u => ?_)⟩
  rw [hlaw u]
  exact hcf u

/-- The negative half-line is open, so its probability is lower semicontinuous under weak
convergence. -/
theorem failure_le_of_tendsto {P : ℕ → ProbabilityMeasure ℝ} {P₀ : ProbabilityMeasure ℝ}
    {q : ℝ} (hP : Tendsto P atTop (𝓝 P₀))
    (h : ∀ a > q, ∀ᶠ j in atTop, failure (P j) < a) : failure P₀ ≤ q := by
  by_contra! hq
  obtain ⟨x, hx, hx'⟩ := exists_between hq
  obtain ⟨j, hj⟩ := (h x hx).exists
  have hx0 : 0 ≤ x := (measureReal_nonneg (μ := (P j : Measure ℝ)) (s := Iio 0)).trans hj.le
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP (isOpen_Iio (a := (0 : ℝ)))
  have hu : (P₀ : Measure ℝ) (Iio 0) ≤ ENNReal.ofReal x := by
    apply hl.trans
    refine liminf_le_of_frequently_le ?_
    refine (h x hx).frequently.mono fun l hl => ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P l : Measure ℝ) (Iio 0))]
    exact ENNReal.ofReal_le_ofReal hl.le
  exact hx'.not_ge (ENNReal.toReal_le_of_le_ofReal hx0 hu)

end

end LargeKT.Canonical

