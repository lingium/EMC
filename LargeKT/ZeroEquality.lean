module

public import LargeKT.UnitLarge

/-!
# The no-negative-jump endpoint

The upper jump range, including the drift endpoint, has a quantitative no-jump bound.
For the lower range, two successive limits on closed cutoffs retain the variance gap.
No absence-of-atoms hypothesis is needed at the final strict threshold.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal

namespace LargeKT.Canonical

noncomputable section

theorem unitLoss_nonneg (η : EnergyMeasure) : 0 ≤ unitLoss η :=
  integral_nonneg fun _ => le_min zero_le_one (abs_nonneg _)

theorem unitLoss_le_energy (η : EnergyMeasure) : unitLoss η ≤ energy η := by
  have hi := gapTest_continuous.integrable_of_hasCompactSupport
    (μ := (η : Measure Coord)) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hi (integrable_const (1 : ℝ)) (fun _ => min_le_left ..)
  rw [integral_const, smul_eq_mul, mul_one, ← energy_real] at h
  exact h

private theorem zero_gap_coord {y : Coord} (h : gapTest y = 0) : y = coord 1 := by
  have h1 : y.val / max (1/3) (1-|y.val|) = 1 := by
    unfold gapTest unitTest at h
    have h0 := (min_le_iff.mp h.le).resolve_left (by norm_num)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have ha := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (le_max_left (1/3) (1-|y.val|))
  rw [div_eq_one_iff_eq ha.ne'] at h1
  have hy : 0 < y.val := h1.symm ▸ ha
  rw [abs_of_pos hy] at h1
  apply Subtype.ext
  norm_num [coord]
  rcases le_total (1/3) (1-y.val) with h2 | h2
  · rw [max_eq_right h2] at h1
    linarith
  · rw [max_eq_left h2] at h1
    linarith

theorem unit_atom_of_zero_loss {η : EnergyMeasure} (he : energy η = 1)
    (hl : unitLoss η = 0) : η = atom (coord 1) := by
  have hi := gapTest_continuous.integrable_of_hasCompactSupport
    (μ := (η : Measure Coord)) (HasCompactSupport.of_compactSpace _)
  have hpos : (0 : Coord → ℝ) ≤ᵐ[η.toMeasure] gapTest :=
    Filter.Eventually.of_forall fun _ => le_min zero_le_one (abs_nonneg _)
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp hl
  have hatom : ∀ᵐ y ∂(η : Measure Coord), y = coord 1 := h0.mono fun _ hy => zero_gap_coord hy
  rw [energy_real, Measure.real] at he
  have hmass := (ENNReal.toReal_eq_one_iff _).mp he
  apply FiniteMeasure.toMeasure_injective
  rw [atom, FiniteMeasure.toMeasure_mk]
  refine Measure.ext fun s hs => ?_
  by_cases hx : coord 1 ∈ s
  · rw [Measure.dirac_apply_of_mem hx, ← hmass]
    exact measure_congr (hatom.mono fun y hy => by simp [hy, hx])
  · rw [Measure.dirac_apply' _ hs, indicator_of_notMem hx]
    exact measure_eq_zero_iff_ae_notMem.mpr (hatom.mono fun _ hy => by rwa [hy])

private theorem gap_equality {V D L B F G p : ℝ}
    (hv : 0 ≤ V) (hd : 0 ≤ D) (hdv : D ≤ V) (hb : 0 ≤ B) (henergy : V + L = 1)
    (hF : 0 ≤ F) (h1 : 1 ≤ F * (Real.exp V - varianceGap V D))
    (h2 : Real.exp (-L + B/2) ≤ G) (h3 : F*G ≤ p) :
    Real.exp (-1) ≤ p ∧ (p = Real.exp (-1) → D+B = 0) := by
  have hg := varianceGap_nonnegative hv hd
  have hF' : Real.exp (-V) ≤ F := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [h1,mul_nonneg hF hg]
  have hG : Real.exp (-L) ≤ G := (Real.exp_le_exp.mpr (by linarith)).trans h2
  have hid : Real.exp (-1) = Real.exp (-V) * Real.exp (-L) := by
    rw [← Real.exp_add, show -V + -L = -1 by linarith]
  have hp := mul_le_mul hF' hG (Real.exp_pos _).le hF
  refine ⟨hid.trans_le (hp.trans h3), ?_⟩
  intro heq
  have he := h3.trans_eq (heq.trans hid)
  have hf : F = Real.exp (-V) := by
    refine le_antisymm ?_ hF'
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hG hF).trans he) (Real.exp_pos _)
  have hB0 : B = 0 := by
    rw [hf] at he
    have hl := Real.exp_le_exp.mp (h2.trans (le_of_mul_le_mul_left he (Real.exp_pos _)))
    linarith
  have hD0 : D = 0 := by
    by_contra hne
    have hpos := hd.lt_of_ne (Ne.symm hne)
    have hgap := varianceGap_pos (hpos.trans_le hdv) hpos
    have h' := mul_pos (Real.exp_pos (-V)) hgap
    rw [hf, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    linarith
  rw [hB0,hD0,zero_add]

def portion (η : EnergyMeasure) (A : Set Coord) : EnergyMeasure :=
  ⟨(η : Measure Coord).restrict A, inferInstance⟩

theorem energy_add (μ ν : EnergyMeasure) : energy (μ+ν) = energy μ + energy ν := by
  simp only [energy, FiniteMeasure.mass, add_apply, NNReal.coe_add]

theorem unitLoss_add (μ ν : EnergyMeasure) : unitLoss (μ+ν) = unitLoss μ + unitLoss ν := by
  have hi (ξ : EnergyMeasure) : Integrable gapTest (ξ : Measure Coord) :=
    gapTest_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [unitLoss, unitLoss, unitLoss, FiniteMeasure.toMeasure_add, integral_add_measure (hi μ) (hi ν)]

theorem law_sum {μ ν : EnergyMeasure} {P Q : ProbabilityMeasure ℝ}
    (hp : Law μ 0 P) (hq : Law ν 0 Q) : Law (μ+ν) 0 (addLaw P Q) := by
  intro u
  have hi (ξ : EnergyMeasure) : Integrable (exponentKernel u) (ξ : Measure Coord) :=
    (kernel_continuous u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [addLaw_characteristic, hp, hq, characteristic, characteristic, characteristic,
    FiniteMeasure.toMeasure_add, integral_add_measure (hi μ) (hi ν)]
  simp [Complex.exp_add]

/-- The exact zero-threshold probability bound and its unique canonical equality measure. -/
theorem zero_equality : ZeroEquality := by
  intro η P hsup he hP
  let A := {y : Coord | y.val ≤ 1/2}
  have hA : MeasurableSet A := measurableSet_le measurable_subtype_coe measurable_const
  let μ := portion η A
  let ν := portion η Aᶜ
  have heq : μ + ν = η := FiniteMeasure.toMeasure_injective
    (Measure.restrict_add_restrict_compl (μ := (η : Measure Coord)) hA)
  have henergy : energy μ + energy ν = 1 := (energy_add μ ν).symm.trans ((congrArg energy heq).trans he)
  have hsmall : ∀ᵐ y ∂(μ : Measure Coord), y.val ∈ Set.Icc (0:ℝ) (1/2) := by
    change ∀ᵐ y ∂(η : Measure Coord).restrict A, _
    rw [ae_restrict_iff' hA]
    filter_upwards [hsup] with y hy ha
    simp only [neg_zero, zero_mul] at hy
    exact ⟨hy,ha⟩
  have hlarge : ∀ᵐ y ∂(ν : Measure Coord), y.val ∈ Set.Icc (1/2:ℝ) 1 := by
    change ∀ᵐ y ∂(η : Measure Coord).restrict Aᶜ, _
    filter_upwards [ae_restrict_mem hA.compl] with y hy
    exact ⟨(lt_of_not_ge hy).le, y.property.2⟩
  obtain ⟨X,hX⟩ := internal_law μ
  obtain ⟨Y,hY⟩ := internal_law ν
  have hlaw : addLaw X Y = P := law_unique (by rw [← heq] at hP; exact law_sum hX hY)
    (by rw [← heq] at hP; exact hP)
  have hV : energy μ ≤ 1 := by linarith [energy_nonneg ν]
  have h1 := horizon_strict (energy_nonneg μ) (bounded_jump_horizon hsmall hV hX)
  have h2 := large_jump_atom hlarge hY
  have h3 : (X : Measure ℝ).real (Set.Iio (1-energy μ)) * (Y : Measure ℝ).real
      (Set.Iic (-energy ν)) ≤ failure P := by
    rw [← hlaw, failure]
    refine add_event X Y measurableSet_Iio ?_
    intro x hx y hy
    rw [Set.mem_Iio] at hx ⊢
    rw [Set.mem_Iic] at hy
    linarith
  obtain ⟨hlo,hclass⟩ := gap_equality (energy_nonneg μ) (unitLoss_nonneg μ)
    (unitLoss_le_energy μ) (unitLoss_nonneg ν) henergy measureReal_nonneg h1 h2 h3
  refine ⟨hlo, fun hx => unit_atom_of_zero_loss he ?_⟩
  rw [← heq, unitLoss_add]
  exact hclass hx

end

end LargeKT.Canonical

