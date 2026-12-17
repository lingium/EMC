module

public import LargeKT.ContactMean
public import LargeKT.NegativePart

/-! The second conditional moment bound at the minimizing distribution. -/

@[expose] public section

open Set Filter MeasureTheory

namespace LargeKT.Canonical

open Barrier

noncomputable section

private theorem below_average_le (X : ProbabilityMeasure ℝ) {z a : ℝ} (ha : 0 ≤ a) (hz : -a ≤ z) :
    jumpAverage X (below 0) z ≤ (X : Measure ℝ).real (Iio a) := by
  have hi : Integrable (fun x => linearAverage (below 0) x z) (X : Measure ℝ) := by
    have hg : Integrable (fun p : ℝ × ℝ => below 0 (p.1 + p.2*z))
        ((X : Measure ℝ).prod segment) := by
      apply Integrable.of_bound ((below_measurable 0).comp (by fun_prop)).aestronglyMeasurable 1
      exact Eventually.of_forall (fun p => by
        simp only [Function.comp_apply, Real.norm_of_nonneg (below_nonneg ..)]; exact below_le ..)
    exact hg.integral_prod_left
  rw [jumpAverage, ← below_average]
  refine integral_mono hi (below_int ..) ?_
  intro x
  let f := fun u => below 0 (x + u*z)
  have hint : Integrable f segment := Integrable.of_bound
    ((below_measurable 0).comp (by fun_prop)).aestronglyMeasurable 1
    (Eventually.of_forall fun u => by
      unfold f
      simp only [Real.norm_of_nonneg (below_nonneg ..)]; exact below_le ..)
  have hle : ∫ u, f u ∂segment ≤ ∫ _u : ℝ, below a x ∂segment := by
    apply integral_mono_ae hint (integrable_const _)
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
    have h₁ := mul_le_mul_of_nonneg_left hz hu.1
    have h₂ := mul_le_mul_of_nonneg_right hu.2 ha
    dsimp only [f]
    rw [below_formula, below_formula]
    split_ifs <;> linarith
  simpa only [integral_const, probReal_univ, one_smul] using! hle

private theorem jump_second {P : ProbabilityMeasure ℝ} {R : VarianceMeasure} {ρ : ℝ}
    (h : Stationary P R ρ) :
    (∫ z, jumpAverage P (below 0) z ∂(R : Measure ℝ)) ≤
      (R : Measure ℝ).real univ * ((1 + ρ) * failure P) := by
  have hi := stationary_integrable h (below_int 0 _)
  have hm : (∫ z, jumpAverage P (below 0) z ∂(R : Measure ℝ)) ≤
      ∫ _ : ℝ, (1 + ρ) * failure P ∂(R : Measure ℝ) := by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [h.actual] with z hz
    rcases le_total 0 z with h0 | h0
    · apply (below_average_le P (a := 0) le_rfl (by simpa)).trans
      change failure P ≤ _
      linarith [mul_pos h.pos h.fail]
    · apply (below_average_le P (a := -z) (by linarith) (by simp)).trans
      have he := hz.2.2
      unfold gain at he
      linarith [mul_le_mul_of_nonneg_left hz.1 h.fail.le]
  rwa [integral_const, smul_eq_mul] at hm

private theorem short_product {P : ProbabilityMeasure ℝ} (h : Exponential P) (a : ℝ) :
    Integrable (fun x => (a-x)*shortfall 0 x) (P : Measure ℝ) := by
  have he : (fun x => (a-x)*shortfall 0 x) = (fun x => a*shortfall 0 x) +
      (Iio 0).indicator (fun x => x^2) := by
    funext x
    by_cases hx : x < 0 <;> simp [shortfall, below_formula, hx]
    ring
  rw [he]
  exact ((Halfline.neg_int h.first).const_mul _).add (h.second.indicator measurableSet_Iio)

theorem Contact.second {m : Minimizer} (c : Contact m) :
    let v := (c.R : Measure ℝ).real univ
    let w := positiveWindow m.P c.ρ c.ρ
    let a := intensity
    (v + a*c.ρ*(1+w))^2 ≤ v + c.ρ*v + a*c.ρ*(v + a*c.ρ*(1+w)) + a*c.ρ^2*(1+w) := by
  intro v w a
  let P := (c.Y : Measure ℝ)
  let m₁ := v + a*c.ρ*(1+w)
  have h := c.stationary
  have hi := short_product h.law.exp (-intensity*c.ρ)
  have he := h.split (shortfall_primitive 0) (below_measurable _) (below_int ..) hi
  have hmean : (∫ x, shortfall 0 x ∂P) = failure c.Y * m₁ := by
    rw [Halfline.neg_mean, c.fail_eq]
    exact c.mean_identity
  have hlow : (∫ x, (2*m₁ - intensity*c.ρ)*shortfall 0 x - m₁^2*below 0 x ∂P) ≤
      ∫ x, (-intensity*c.ρ-x)*shortfall 0 x ∂P := by
    have hg := ((Halfline.neg_int h.law.exp.first).const_mul (2*m₁ - intensity*c.ρ)).sub'
      ((below_int 0 P).const_mul (m₁^2))
    apply integral_mono hg hi
    intro x
    simp only [shortfall, below_formula]
    split <;> nlinarith [sq_nonneg (m₁+x)]
  rw [integral_sub ((Halfline.neg_int h.law.exp.first).const_mul _) ((below_int 0 P).const_mul _),
    integral_const_mul, hmean, integral_const_mul, below_average] at hlow
  have hhi : jumpAverage c.Y (below 0) (-c.ρ) ≤ failure c.Y * (1 + w) := by
    apply (below_average_le _ c.pos.le le_rfl).trans
    have he' := c.external_window
    rw [gain, neg_neg] at he'
    unfold w
    linarith
  have hlow' := hlow.trans_eq he
  have hj : (∫ z, jumpAverage c.Y (below 0) z ∂(c.R : Measure ℝ)) ≤
      v * ((1+c.ρ) * failure c.Y) := jump_second h
  have hext := mul_le_mul_of_nonneg_left hhi (mul_nonneg intensity_pos.le (sq_nonneg c.ρ))
  change (2*m₁ - intensity*c.ρ)*(failure c.Y*m₁) - m₁^2 * failure c.Y ≤ _ at hlow'
  apply (mul_le_mul_iff_right₀ h.fail).mp
  unfold m₁ at hlow'
  unfold a at hlow' ⊢
  linarith only [hlow', hj, hext]

end

end LargeKT.Canonical
