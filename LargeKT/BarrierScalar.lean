module

public import LargeKT.BarrierLines

/-!
# Scalar lower bounds for the contact comparison

Write the unit Poisson solution in terms of `x = exp(-s)`. Retain the quadratic
term in the lower bound. The sign of its coefficient gives two affine bounds, each
controlled by the sign of a cubic polynomial.
-/

@[expose] public section

open Real

namespace LargeKT.Barrier

noncomputable section

def margin (a c ρ u s : ℝ) :=
  (c - a * (Real.exp 1 - 2) + a * (profile s - 1)) * Real.exp (ρ*s) - u * decay s

variable {a c ρ u v s : ℝ}

private theorem margin_of_line {A B C M : ℝ} (hs : 0 ≤ s) (hv : 0 < v) (hC : 0 ≤ C)
    (hline : LineBound A B C ρ s)
    (hm : v * ((A + B * Real.exp (-s)) * Real.exp (ρ*s) - C * Real.exp (-s)) ≤ M) :
    v * (s*(1+s)) < (1+s)*M + v*(5/6*s^2/ρ) := by
  have h1 : (1+s) * Real.exp (-s) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _), add_comm]
    exact Real.add_one_le_exp s
  unfold LineBound at hline
  rw [show (ρ-1)*s = -s + ρ*s by ring, Real.exp_add] at hline
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hv.le hC)
  have h3 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+s)
  linarith only [h2, h3, mul_lt_mul_of_pos_left hline hv]

private theorem margin_small (hs : 0 ≤ s) (hr : 0 < ρ) (hr' : ρ ≤ 0.625)
    (hv : 0.68 ≤ v) (hv' : v ≤ 1) (hu : u ≤ 0)
    (ha : 0.458 ≤ a) (he : a * (Real.exp 1 - 2) ≤ 0.330)
    (hc : 0.5 * Real.sqrt v ≤ c) :
    0 < margin a c ρ u s ∧
      v * (s*(1+s)) < (1+s)*margin a c ρ u s + v*(5/6*s^2/ρ) := by
  have hv0 : 0 < v := by linarith
  have hlo : 0.824 ≤ Real.sqrt v := (Real.le_sqrt (by norm_num) hv0.le).mpr (by linarith)
  have hhi : Real.sqrt v ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by linarith⟩
  have hA : 0.12 * v ≤ c - a * (Real.exp 1 - 2) := by
    nlinarith [Real.sq_sqrt hv0.le, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  have hB : 0.229 * v * Real.exp (-s) ≤ a * (profile s - 1) := by
    have h1 : 0.229 * v ≤ a / 2 := by linarith
    have h2 : Real.exp (-s) / 2 ≤ profile s - 1 :=
      by linarith [profile_lower s, sq_nonneg (Real.exp (-s))]
    linarith only [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-s)).le,
      mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ a)]
  have hm : v * ((0.12 + 0.229 * Real.exp (-s)) * Real.exp (ρ*s) - 0 * Real.exp (-s)) ≤
      margin a c ρ u s := by
    unfold margin
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hA hB) (Real.exp_pos (ρ*s)).le,
      mul_nonpos_of_nonpos_of_nonneg hu (decay_nonneg s)]
  exact ⟨lt_of_lt_of_le (by rw [zero_mul, sub_zero]; positivity) hm,
    margin_of_line hs hv0 le_rfl (line_small hr hs hr') hm⟩

private theorem two_margin_lines (hs : 0 ≤ s) (hu : 0 ≤ u) (ha : 0.458 ≤ a) :
    let x := Real.exp (-s)
    let y := Real.exp (ρ*s)
    let A := c - a * (Real.exp 1 - 2)
    (A + 0.229*x)*y - u/2*x ≤ margin a c ρ u s ∨
    (A + 0.305*x)*y - u*x ≤ margin a c ρ u s := by
  intro x y A
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hy : 0 < y := Real.exp_pos _
  have hp : 0.229*x + 0.076*x^2 ≤ a * (profile s - 1) := by
    have hR : x/2 + x^2/6 ≤ profile s - 1 := by
      unfold x
      linarith only [profile_lower s]
    linarith only [mul_le_mul ha hR (by positivity) (by linarith : 0 ≤ a), sq_nonneg x]
  have hmain : (A + 0.229*x + 0.076*x^2)*y - u*((x+x^2)/2) ≤ margin a c ρ u s := by
    have hd : decay s ≤ (x+x^2)/2 := decay_upper hs
    change _ ≤ (A + a * (profile s - 1)) * y - u * decay s
    linarith only [mul_le_mul_of_nonneg_right hp hy.le, mul_le_mul_of_nonneg_left hd hu]
  rcases le_total (u/2) (0.076*y) with h | h
  · left
    linarith only [hmain, mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  · right
    have hx2 : 0 ≤ x - x^2 := by nlinarith
    linarith only [hmain, mul_le_mul_of_nonneg_right h hx2]

private theorem positive_line {A B C M x y : ℝ} (hA : v / 6 ≤ A) (hB : 0 ≤ B)
    (hend : v / 6 ≤ A + B - C) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 1 ≤ y) (hv : 0 < v)
    (h : (A+B*x)*y - C*x ≤ M) : v / 6 ≤ M := by
  have hh := mul_le_mul_of_nonneg_left hy
    (show 0 ≤ A + B*x from add_nonneg (by linarith) (mul_nonneg hB hx))
  linarith only [h, hh, mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hx1),
    mul_le_mul_of_nonneg_right hend hx]


private theorem margin_large (hs : 0 ≤ s) (hr : 0 < ρ) (hr' : ρ ≤ 0.68)
    (hv : 1 ≤ v) (hv' : v ≤ 1.17) (hvrel : v = 1 + ρ*u)
    (hu : 0 ≤ u) (hu' : u ≤ 0.542 - 0.458 * ρ)
    (ha : 0.458 ≤ a) (he : a * (Real.exp 1 - 2) ≤ 0.330)
    (hc : 0.5 * Real.sqrt v ≤ c) (hcu : 0.24 ≤ c-u) :
    0 < margin a c ρ u s ∧
      v * (s*(1+s)) < (1+s)*margin a c ρ u s + v*(5/6*s^2/ρ) := by
  let A := c - a * (Real.exp 1 - 2)
  let x := Real.exp (-s)
  let y := Real.exp (ρ*s)
  have hv0 := zero_lt_one.trans_le hv
  have hlo : 1 ≤ Real.sqrt v := Real.one_le_sqrt.mpr hv
  have hhi : Real.sqrt v ≤ 1.1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hA : 0.17 * v ≤ A := by
    unfold A
    nlinarith [Real.sq_sqrt hv0.le, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  have hA' : v / 6 ≤ A := by linarith
  have hB : v / 6 ≤ A + 0.305 - u := by unfold A; linarith
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hy : 1 ≤ y := Real.one_le_exp_iff.mpr (mul_nonneg hr.le hs)
  have hlines : (A + 0.229*x)*y - u/2*x ≤ margin a c ρ u s ∨
      (A + 0.305*x)*y - u*x ≤ margin a c ρ u s := two_margin_lines hs hu ha
  have hp : v / 6 ≤ margin a c ρ u s := by
    rcases hlines with h | h
    · exact positive_line hA' (by norm_num) (by linarith) hx.le hx1 hy hv0 h
    · exact positive_line hA' (by norm_num) hB hx.le hx1 hy hv0 h
  refine ⟨lt_of_lt_of_le (by positivity) hp, ?_⟩
  rcases le_total ρ 0.4 with hlow | hhigh
  · linarith only [mul_lt_mul_of_pos_left (line_low (s := s) hr hlow) hv0,
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1+s)]
  have hub : u ≤ (0.48 - 0.4 * ρ) * v := by rw [hvrel]; exact normalized_u hhigh hr' hu'
  have hy0 := zero_le_one.trans hy
  rcases hlines with h | h
  · refine margin_of_line hs hv0 (by linarith) (line_first hs hhigh hr') ?_
    have hB' := mul_le_mul_of_nonneg_right (show 0.195 * v ≤ 0.229 by linarith) hx.le
    change v * ((0.17 + 0.195*x)*y - (0.24-0.2*ρ)*x) ≤ _
    linarith only [h, mul_le_mul_of_nonneg_right (add_le_add hA hB') hy0,
      mul_le_mul_of_nonneg_right hub hx.le]
  · refine margin_of_line hs hv0 (by linarith) (line_second hs hhigh hr') ?_
    have hB' := mul_le_mul_of_nonneg_right (show 0.260 * v ≤ 0.305 by linarith) hx.le
    change v * ((0.17 + 0.260*x)*y - (0.48-0.4*ρ)*x) ≤ _
    linarith only [h, mul_le_mul_of_nonneg_right (add_le_add hA hB') hy0,
      mul_le_mul_of_nonneg_right hub hx.le]

/-- The strict scalar comparison allows `b` to vary over the entire interval `[0,v]`. -/
theorem scalar_comparison {b : ℝ} (hs : 0 ≤ s) (hr : 0 < ρ) (hrv : ρ ≤ 0.625 * Real.sqrt v)
    (hv : 0.68 ≤ v) (hv' : v ≤ 1.17) (hb : 0 ≤ b) (hbv : b ≤ v) (hvrel : v = 1 + ρ*u)
    (hu : u ≤ 0.542 - 0.458 * ρ)
    (ha : 0.458 ≤ a) (he : a * (Real.exp 1 - 2) ≤ 0.330)
    (hc : 0.5 * Real.sqrt v ≤ c) (hcu : 0.24 ≤ c-u) :
    0 < ρ * margin a c ρ u s + b * (profile s * unitExponent s - ρ * s) := by
  have hv0 : 0 < v := by linarith
  have hboth : 0 < margin a c ρ u s ∧
      v * (s*(1+s)) < (1+s)*margin a c ρ u s + v*(5/6*s^2/ρ) := by
    rcases le_total v 1 with hv1 | hv1
    · have hsqrt : Real.sqrt v ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
      have hr' : ρ ≤ 0.625 := by linarith
      have hu0 : u ≤ 0 := by nlinarith
      exact margin_small hs hr hr' hv hv1 hu0 ha he hc
    · have hsqrt : Real.sqrt v ≤ 1.088 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
      exact margin_large hs hr (by linarith) hv1 hv' hvrel (by nlinarith) hu ha he hc hcu
  rcases le_total (ρ*s) (profile s * unitExponent s) with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos hr hboth.1) (mul_nonneg hb (sub_nonneg.mpr h))
  · have hnew := mul_lt_mul_of_pos_right hboth.2 hr
    rw [add_mul, mul_assoc v (5/6*s^2/ρ), div_mul_cancel₀ _ hr.ne'] at hnew
    have hmain : 0 < ρ * margin a c ρ u s + v * (profile s * unitExponent s - ρ*s) := by
      apply pos_of_mul_pos_right _ (show 0 ≤ 1+s by linarith)
      linarith only [hnew, mul_le_mul_of_nonneg_left (profile_product hs) hv0.le]
    linarith only [hmain, mul_le_mul_of_nonneg_left hbv (sub_nonneg.mpr h)]

end

end LargeKT.Barrier

