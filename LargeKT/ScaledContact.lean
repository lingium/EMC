module

public import LargeKT.Primitives

/-! The contact distribution and its variance measure after the supporting rescaling. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set

namespace LargeKT.Canonical

noncomputable section

open Barrier

/-- The scaled distribution with its actual internal variance measure. -/
structure Stationary (P : ProbabilityMeasure ℝ) (R : VarianceMeasure) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  fail : 0 < failure P
  var : 0 < (R : Measure ℝ).real univ
  law : JumpLaw P (-intensity*ρ) (R + externalVar ρ)
  all : ∀ z : ℝ, -ρ ≤ z → gain P z ≤ failure P * z
  actual : ∀ᵐ z ∂(R : Measure ℝ), -ρ ≤ z ∧ z ≤ 1 ∧ gain P z = failure P * z

namespace Contact

variable {m : Minimizer}

def Y (c : Contact m) := dilate m.P c.ρ

theorem bounded (c : Contact m) : BoundedJumps m.η (max 1 (1/c.ρ)) := by
  filter_upwards [c.actual, c.price.finite] with y hy hf
  exact ⟨hf, abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left ..)) hy.1,
    le_trans ((le_div_iff₀ c.pos).mpr (by rw [mul_comm]; exact hy.2.1)) (le_max_right ..)⟩⟩

def R (c : Contact m) := dilateVar (varMeasure c.bounded) c.ρ

theorem R_pos (c : Contact m) : 0 < (c.R : Measure ℝ).real univ := by
  rw [R, dilateVar_mass]
  exact mul_pos (sq_pos_of_pos c.pos) (m.positive.trans_le (var_mass c.bounded))

theorem fail_eq (c : Contact m) : failure c.Y = failure m.P := by
  have h : (fun x : ℝ => c.ρ*x) ⁻¹' Iio 0 = Iio 0 := by
    ext x
    simpa [Set.mem_Iio] using (show c.ρ*x < c.ρ*0 ↔ x < 0 from mul_lt_mul_iff_right₀ c.pos)
  rw [failure, Y, dilate, ProbabilityMeasure.toMeasure_map, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iio, h]
  rfl

theorem gain_eq (c : Contact m) (x : ℝ) : gain c.Y (c.ρ*x) = gain m.P x := by
  have h : (fun y : ℝ => c.ρ*y) ⁻¹' Iio (-(c.ρ*x)) = Iio (-x) := by
    ext y
    simp only [mem_preimage, mem_Iio, ← mul_neg, mul_lt_mul_iff_right₀ c.pos]
  rw [gain,c.fail_eq,Y, dilate, ProbabilityMeasure.toMeasure_map, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iio, h]
  rfl

theorem all_gains (c : Contact m) (z : ℝ) (hz : -c.ρ ≤ z) :
    gain c.Y z ≤ failure c.Y * z := by
  have h := c.price.upper (x := z/c.ρ) ((le_div_iff₀ c.pos).mpr (by simpa))
  rw [← c.gain_eq, mul_div_cancel₀ _ c.pos.ne'] at h
  rw [c.fail_eq]
  refine h.trans_eq ?_
  rw [mul_comm c.ρ, mul_assoc, mul_div_cancel₀ _ c.pos.ne']

theorem actual_gains (c : Contact m) :
    ∀ᵐ z ∂(c.R : Measure ℝ), -c.ρ ≤ z ∧ z ≤ 1 ∧ gain c.Y z = failure c.Y * z := by
  have hp : MeasurableSet {z | -c.ρ ≤ z ∧ z ≤ 1 ∧ gain c.Y z = failure c.Y * z} :=
    measurableSet_Ici.inter (measurableSet_Iic.inter
      (measurableSet_eq_fun (gain_measurable _) (by fun_prop)))
  refine ae_dilateVar hp <| ae_var c.bounded (hp.preimage (by fun_prop)) ?_
  filter_upwards [c.actual] with y hy
  refine ⟨by simpa using mul_le_mul_of_nonneg_left hy.1 c.pos.le, hy.2.1, ?_⟩
  rw [c.gain_eq, hy.2.2, c.fail_eq]
  ring

theorem scaled_internal (c : Contact m) {X : ProbabilityMeasure ℝ} (hX : Law m.η 0 X) :
    JumpLaw (dilate X c.ρ) 0 c.R := by
  simpa only [mul_zero,R] using (internal_jumpLaw c.bounded hX).dilate c.ρ

theorem external_window (c : Contact m) :
    -gain c.Y (-c.ρ) = failure c.Y * positiveWindow m.P c.ρ c.ρ := by
  have he : {x : ℝ | 0 ≤ c.ρ*x ∧ c.ρ*x < c.ρ} = Iio 1 \ Iio 0 := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_Iio, not_lt,
      mul_nonneg_iff_of_pos_left c.pos, and_comm]
    rw [show c.ρ*x < c.ρ ↔ x < 1 by simpa using
      (show c.ρ*x < c.ρ*1 ↔ x < 1 from mul_lt_mul_iff_right₀ c.pos)]
    exact and_comm
  rw [show -c.ρ = c.ρ*(-1) by ring, c.gain_eq, positiveWindow, he, c.fail_eq,
    mul_div_cancel₀ _ m.lower.ne', measureReal_sdiff (Iio_subset_Iio zero_le_one) measurableSet_Iio,
    gain, neg_neg, neg_sub]
  rfl

theorem stationary (c : Contact m) : Stationary c.Y c.R c.ρ := by
  refine ⟨c.pos, c.fail_eq.symm ▸ m.lower, c.R_pos, ?_, c.all_gains, c.actual_gains⟩
  obtain ⟨X,hX⟩ := internal_law m.η
  have he : c.Y = addLaw (dilate X c.ρ) (poissonLaw c.ρ) := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFun
    ext1 t
    rw [Y, dilate, ProbabilityMeasure.toMeasure_map, charFun_map_mul, m.law,
      addLaw_characteristic, dilate, ProbabilityMeasure.toMeasure_map, charFun_map_mul, hX,
      poisson_law, characteristic, characteristic, characteristic, FiniteMeasure.toMeasure_zero,
      integral_zero_measure]
    simp [Complex.exp_add, mul_assoc]
  rw [he]
  simpa using (c.scaled_internal hX).combine (external_jumpLaw c.ρ)

end Contact

end

end LargeKT.Canonical

