module

public import LargeKT.PoissonTail
public import LargeKT.ScaledContact

/-! Integrating the three pointwise inequalities for the internal law. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory

namespace LargeKT.Halfline

open Canonical Barrier

noncomputable section

variable {m : Minimizer} {c : Contact m} {X : ProbabilityMeasure ℝ}

theorem dilated_add (c : Contact m) (hX : Law m.η 0 X) :
    c.Y = addLaw (dilate X c.ρ) (poissonLaw c.ρ) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext t
  rw [Contact.Y, dilate, ProbabilityMeasure.toMeasure_map, charFun_map_mul, m.law,
    addLaw_characteristic, dilate, ProbabilityMeasure.toMeasure_map, charFun_map_mul, hX,
    poisson_law, characteristic, characteristic, characteristic, FiniteMeasure.toMeasure_zero,
    integral_zero_measure]
  simp [Complex.exp_add, mul_assoc]

theorem conditional_integral (c : Contact m) (hX : Law m.η 0 X) {f : ℝ → ℝ}
    (hm : Measurable f) (hf : Integrable f (c.Y : Measure ℝ)) :
    Integrable (fun x : ℝ => ∫ n : ℕ, f (x - c.ρ*n) ∂Z) (dilate X c.ρ : Measure ℝ) ∧
      (∫ x, (∫ n : ℕ, f (x - c.ρ*n) ∂Z) ∂(dilate X c.ρ : Measure ℝ)) =
        ∫ y, f y ∂(c.Y : Measure ℝ) := by
  let V := (dilate X c.ρ : Measure ℝ)
  let W := (poissonLaw c.ρ : Measure ℝ)
  have he : (c.Y : Measure ℝ) = V ∗ W := by rw [dilated_add c hX]; rfl
  have hg (x : ℝ) : (∫ n : ℕ, f (x - c.ρ*n) ∂Z) = ∫ y, f (x+y) ∂W := by
    unfold W
    have hm' : Measurable (fun y : ℝ => f (x+y)) := hm.comp (show Measurable (fun y : ℝ => x+y) by fun_prop)
    rw [poissonLaw, Measure.coe_toProbabilityMeasure, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) hm'.aestronglyMeasurable]
    simp [Z, rate, sub_eq_add_neg]
  rw [he] at hf ⊢
  simp_rw [hg]
  rw [integral_conv hf]
  refine ⟨?_, rfl⟩
  rw [Measure.conv] at hf
  have hint := hf.comp_measurable (by fun_prop)
  exact hint.integral_prod_left

theorem contact_integrals (c : Contact m) (hX : Law m.η 0 X) :
    let P := (dilate X c.ρ : Measure ℝ)
    Integrable (hit c.ρ) P ∧ Integrable (nextHit c.ρ) P ∧ Integrable (negPay c.ρ) P ∧
    (∫ x, hit c.ρ x ∂P) = failure m.P ∧
    (∫ x, nextHit c.ρ x ∂P) = failure m.P * (1 + positiveWindow m.P c.ρ c.ρ) ∧
    (∫ x, negPay c.ρ x ∂P) = ∫ x in Iio 0, -x ∂(c.Y : Measure ℝ) := by
  intro P
  obtain ⟨h1, h1'⟩ := conditional_integral c hX (below_measurable 0) (below_int ..)
  obtain ⟨h2, h2'⟩ := conditional_integral c hX (below_measurable c.ρ) (below_int ..)
  obtain ⟨h3, h3'⟩ := conditional_integral c hX (shortfall_cont 0).measurable
    (neg_int c.stationary.law.exp.first)
  refine ⟨h1, h2, h3, h1'.trans ?_, h2'.trans ?_, h3'.trans (neg_mean _)⟩
  · exact (below_average ..).trans c.fail_eq
  · have h := c.external_window
    rw [gain, neg_neg, c.fail_eq] at h
    rw [below_average]
    linarith

theorem scale_and_loss {P : ProbabilityMeasure ℝ} {ρ v F w : ℝ} (hr : 0 < ρ)
    (hv : 0 < v) (hF : 0 < F) (hupper : F ≤ q) (hX : Integrable (fun x => x) (P : Measure ℝ))
    (hmean : (∫ x, x ∂(P : Measure ℝ)) = 0)
    (hneg : (∫ x, shortfall 0 x ∂(P : Measure ℝ)) ≤ positiveMean ρ v * failure P)
    (hi : Integrable (hit ρ) (P : Measure ℝ))
    (hj : Integrable (nextHit ρ) (P : Measure ℝ))
    (hpay : Integrable (negPay ρ) (P : Measure ℝ))
    (hi' : (∫ x, hit ρ x ∂(P : Measure ℝ)) = F)
    (hj' : (∫ x, nextHit ρ x ∂(P : Measure ℝ)) = F * (1+w))
    (hpay' : (∫ x, negPay ρ x ∂(P : Measure ℝ)) = F * (v + intensity*ρ*(1+w))) :
    ρ/intensity ≤ positiveMean ρ v ∧
      α*v / (positiveMean ρ v - 0.168 * ρ) ≤ intensity * ((1-F)/F - w) := by
  let μ := (P : Measure ℝ)
  let L := positiveMean ρ v
  have hL : ρ < L := (mean_root hr hv).1
  have hf : Integrable (fun x => negPay ρ x - intensity * ρ * nextHit ρ x) μ :=
    hpay.sub (hj.const_mul _)
  have hfe : ∫ x, negPay ρ x - intensity * ρ * nextHit ρ x ∂μ = F*v := by
    rw [integral_sub hpay (hj.const_mul _), integral_const_mul, hpay', hj']
    ring
  have hpay_le : F*v ≤ ∫ x, shortfall 0 x ∂μ := by
    rw [← hfe]
    apply integral_mono hf (neg_int hX)
    intro x
    dsimp only
    rw [negPay_eq, shortfall, below_formula]
    split
    · rename_i hx
      rw [hit_negative hr hx]
      linarith
    · rename_i hx
      linarith [mul_nonneg (not_lt.mp hx) (hit_nonneg ρ x)]
  have hpos : 0 < failure P := by
    have hl := (mul_pos hF hv).trans_le (hpay_le.trans hneg)
    exact pos_of_mul_pos_right hl (hr.trans hL).le
  have h₁ : α*ρ * failure P ≤ ρ * (F-q) + α*intensity * ∫ x, shortfall 0 x ∂μ := by
    have h : (∫ x, α * ρ * below 0 x ∂μ) ≤
        ∫ x, ρ * (hit ρ x - q) + α * intensity * (shortfall 0 x + x) ∂μ :=
      integral_mono ((below_int 0 μ).const_mul _) (((hi.sub (integrable_const q)).const_mul _).add
        (((neg_int hX).add hX).const_mul _)) (scale_ineq hr)
    have hu : Integrable (fun x => ρ * (hit ρ x - q)) μ := (hi.sub' (integrable_const _)).const_mul _
    have hv' : Integrable (fun x => α * intensity * (shortfall 0 x + x)) μ :=
      ((neg_int hX).add hX).const_mul _
    rw [integral_add hu hv', integral_const_mul, integral_const_mul,
      integral_const_mul, integral_sub hi (integrable_const q), integral_add (neg_int hX) hX,
      integral_const, probReal_univ, one_smul, below_average, hmean, add_zero, hi'] at h
    exact h
  have hscale : ρ / intensity ≤ L := by
    rw [div_le_iff₀ intensity_pos]
    apply (mul_le_mul_iff_left₀ (mul_pos α_pos hpos)).mp
    change (∫ x, shortfall 0 x ∂μ) ≤ L * failure P at hneg
    linarith only [h₁, mul_le_mul_of_nonneg_left hneg (mul_pos α_pos intensity_pos).le,
      mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hupper)]
  have htwo : 2*ρ ≤ L := by
    have h := (div_le_iff₀ intensity_pos).mp hscale
    linarith [mul_le_mul_of_nonneg_left intensity_bounds.2 (hr.trans hL).le]
  have h₂ : α * (F*v) ≤ α * ((∫ x, shortfall 0 x ∂μ) - L * failure P) +
      L * (F-q) + intensity * (L-0.168*ρ) * (1 - F*(1+w)) := by
    have hint := ((neg_int hX).sub' ((below_int 0 μ).const_mul L)).const_mul α
    have hint' := (hi.sub' (integrable_const q)).const_mul L
    have hint'' := ((integrable_const 1).sub' hj).const_mul (intensity * (L-0.168*ρ))
    have h : (∫ x, α * (negPay ρ x - intensity*ρ * nextHit ρ x) ∂μ) ≤
        ∫ x, α * (shortfall 0 x - L*below 0 x) + L * (hit ρ x - q) +
          intensity * (L - 0.168*ρ) * (1-nextHit ρ x) ∂μ :=
      integral_mono (hf.const_mul α) ((hint.add hint').add hint'') (loss_ineq hr htwo)
    have hboth : Integrable (fun x => α * (shortfall 0 x - L*below 0 x) + L * (hit ρ x - q)) μ :=
      hint.add hint'
    rw [integral_add hboth hint'', integral_add hint hint',
      integral_const_mul, hfe, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (neg_int hX) ((below_int 0 μ).const_mul L), integral_const_mul, below_average,
      integral_sub hi (integrable_const q), integral_sub (integrable_const 1) hj, hi', hj',
      integral_const, integral_const, probReal_univ, one_smul, one_smul] at h
    exact h
  refine ⟨hscale, ?_⟩
  change α*v/(L - 0.168*ρ) ≤ _
  rw [div_le_iff₀ (by linarith : 0 < L - 0.168*ρ)]
  apply (mul_le_mul_iff_left₀ hF).mp
  rw [mul_right_comm _ (L-0.168*ρ) F, mul_assoc intensity _ F, sub_mul, div_mul_cancel₀ _ hF.ne']
  change (∫ x, shortfall 0 x ∂μ) ≤ L * failure P at hneg
  linarith only [h₂, mul_nonpos_of_nonneg_of_nonpos α_pos.le (sub_nonpos.mpr hneg),
    mul_nonpos_of_nonneg_of_nonpos (hr.trans hL).le (sub_nonpos.mpr hupper)]

end

end LargeKT.Halfline
