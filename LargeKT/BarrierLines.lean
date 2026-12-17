module

public import LargeKT.BarrierProfile

/-!
# Three univariate estimates for the contact comparison

Use affine lower bounds for `exp(ρs)` and `exp((ρ-1)s)`. Clearing denominators
gives a quadratic in `s` with strictly negative discriminant. Four rational
coefficients of a cubic in `ρ` determine its sign.
-/

@[expose] public section

open Real

namespace LargeKT.Barrier

noncomputable section

private def CubicPositive (l h a b c d : ℝ) : Prop :=
  0 < a + b*l + c*l^2 + d*l^3 ∧
  0 < 3*a + b*(2*l+h) + c*(l^2+2*l*h) + 3*d*l^2*h ∧
  0 < 3*a + b*(l+2*h) + c*(h^2+2*l*h) + 3*d*l*h^2 ∧
  0 < a + b*h + c*h^2 + d*h^3

private theorem cubic_positive {l h a b c d x : ℝ}
    (hp : CubicPositive l h a b c d) (hl : l ≤ x) (hh : x ≤ h) :
    0 < a + b*x + c*x^2 + d*x^3 := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  rcases hl.eq_or_lt with rfl | hlo
  · exact h0
  have hlen : 0 < h-l := sub_pos.mpr (hlo.trans_le hh)
  have hu : 0 < x-l := sub_pos.mpr hlo
  have hv : 0 ≤ h-x := sub_nonneg.mpr hh
  apply pos_of_mul_pos_right _ (pow_nonneg hlen.le 3)
  calc
    0 < (a + b*l + c*l^2 + d*l^3) * (h-x)^3 +
        (3*a + b*(2*l+h) + c*(l^2+2*l*h) + 3*d*l^2*h) * (h-x)^2 * (x-l) +
        (3*a + b*(l+2*h) + c*(h^2+2*l*h) + 3*d*l*h^2) * (h-x) * (x-l)^2 +
        (a + b*h + c*h^2 + d*h^3) * (x-l)^3 := by positivity
    _ = _ := by ring

private def QuadraticCertificate (l h p q d c e : ℝ) : Prop :=
  0 ≤ e ∧ 0 < p-c+e*l ∧
  CubicPositive l h
    (4*(p-c)*(5/6))
    (4*((p-c)*(q-1)+e*(5/6))-(p+q-1)^2)
    (4*((p-c)*d+e*(q-1))-2*(p+q-1)*d)
    (4*e*d-d^2)

private theorem quadratic_positive {l h p q d c e ρ : ℝ}
    (hc : QuadraticCertificate l h p q d c e)
    (hr : 0 < ρ) (hl : l ≤ ρ) (hh : ρ ≤ h) (s : ℝ) :
    c - e*ρ + s*(1+s) < (1+s)*(p+(q+d*ρ)*s) + 5/6*s^2/ρ := by
  obtain ⟨he, hc, hp⟩ := hc
  have hd := cubic_positive hp hl hh
  let a := p-c+e*ρ
  let b := p+q+d*ρ-1
  let z := q+d*ρ-1+(5/6)/ρ
  have ha : 0 < a := hc.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hl he) _)
  have hdisc : 0 < 4*a*z-b^2 := by
    apply pos_of_mul_pos_right _ hr.le
    unfold z
    rw [mul_comm ρ, sub_mul, mul_assoc, add_mul, div_mul_cancel₀ _ hr.ne']
    unfold a b
    linarith only [hd]
  have hquad : 0 < a + b*s + z*s^2 := by
    by_cases hs : s = 0
    · simpa [hs] using ha
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*a by positivity)
    calc
      0 < (2*a+b*s)^2 + (4*a*z-b^2)*s^2 := by positivity
      _ = _ := by ring
  unfold a b z at hquad
  simp only [div_eq_mul_inv] at hquad ⊢
  linarith only [hquad]

private theorem lower_line {x₀ H : ℝ} (hp : 0 ≤ H) (hH : H ≤ Real.exp x₀) (x : ℝ) :
    H * (1 - x₀ + x) ≤ Real.exp x := by
  by_cases h : 0 ≤ 1 - x₀ + x
  · refine (mul_le_mul_of_nonneg_right hH h).trans ?_
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - x₀)) (Real.exp_pos x₀).le
    rw [← Real.exp_add, add_sub_cancel] at hh
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp h).le).trans (Real.exp_pos _).le

def LineBound (A B C ρ s : ℝ) : Prop :=
  C + s * (1 + s) < (1 + s) * (A * Real.exp (ρ * s) + B * Real.exp ((ρ - 1) * s)) +
    5 / 6 * s ^ 2 / ρ

private theorem line_certificate {l h ρ s : ℝ} (hr : 0 < ρ) (hs : 0 ≤ s)
    (hl : l ≤ ρ) (hh : ρ ≤ h) (A B c e z t a b : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ Real.exp z) (hb : b ≤ Real.exp t)
    (hcert : QuadraticCertificate l h
      (A*a*(1-z)+B*b*(1-t)) (-(B*b)) (A*a+B*b) c e) :
    LineBound A B (c-e*ρ) ρ s := by
  have hx := quadratic_positive hcert hr hl hh s
  have h₁ := mul_le_mul_of_nonneg_left (lower_line ha0 ha (ρ*s)) hA
  have h₂ := mul_le_mul_of_nonneg_left (lower_line hb0 hb ((ρ-1)*s)) hB
  refine hx.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  linarith only [h₁, h₂]


private theorem exp_half : (1.648 : ℝ) ≤ Real.exp 0.5 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem exp_neg_quarter : (0.778 : ℝ) ≤ Real.exp (-0.25) := by
  have h := (abs_le.mp (Real.exp_bound (x := -0.25) (n := 5) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem line_small {ρ s : ℝ} (hr : 0 < ρ) (hs : 0 ≤ s) (hh : ρ ≤ 0.625) :
    LineBound 0.12 0.229 0 ρ s := by
  have h := line_certificate hr hs hr.le hh 0.12 0.229 0 0 0.5 (-0.25) 1.648 0.778
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_half exp_neg_quarter
    (by norm_num [QuadraticCertificate, CubicPositive])
  simpa using h

theorem line_first {ρ s : ℝ} (hs : 0 ≤ s) (hl : 0.4 ≤ ρ) (hh : ρ ≤ 0.68) :
    LineBound 0.17 0.195 (0.24 - 0.2 * ρ) ρ s := by
  exact line_certificate (by linarith) hs hl hh 0.17 0.195 0.24 0.2 0.5 (-0.25) 1.648 0.778
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_half exp_neg_quarter
    (by norm_num [QuadraticCertificate, CubicPositive])

theorem line_second {ρ s : ℝ} (hs : 0 ≤ s) (hl : 0.4 ≤ ρ) (hh : ρ ≤ 0.68) :
    LineBound 0.17 0.260 (0.48 - 0.4 * ρ) ρ s := by
  have h₁ : (1.349 : ℝ) ≤ Real.exp 0.3 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.3) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h₂ : (0.818 : ℝ) ≤ Real.exp (-0.2) := by
    have h := (abs_le.mp (Real.exp_bound (x := -0.2) (n := 5) (by norm_num) (by decide))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  exact line_certificate (by linarith) hs hl hh 0.17 0.260 0.48 0.4 0.3 (-0.2) 1.349 0.818
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂
    (by norm_num [QuadraticCertificate, CubicPositive])

/-- Convert `u ≤ 0.542 - 0.458 ρ` into an upper bound suitable for the two affine estimates. -/
theorem normalized_u {ρ u : ℝ} (hl : 0.4 ≤ ρ) (hh : ρ ≤ 0.68)
    (hu : u ≤ 0.542 - 0.458 * ρ) :
    u ≤ (0.48 - 0.4 * ρ) * (1 + ρ * u) := by
  have hp := cubic_positive (a := -0.062) (b := 0.48*0.542-0.4+0.458)
    (c := -(0.48*0.458+0.4*0.542)) (d := 0.4*0.458)
    (by norm_num [CubicPositive]) hl hh
  have hpos : 0 ≤ 1 - (0.48 - 0.4 * ρ) * ρ := by nlinarith [sq_nonneg ρ]
  linarith only [hp, mul_le_mul_of_nonneg_left hu hpos]

theorem line_low {ρ s : ℝ} (hr : 0 < ρ) (hh : ρ ≤ 0.4) :
    s * (1 + s) < (1 + s) / 6 + 5 / 6 * s ^ 2 / ρ := by
  have h : 25 / 12 * s ^ 2 ≤ 5 / 6 * s ^ 2 / ρ := by
    rw [le_div_iff₀ hr]
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg s)]
  nlinarith only [h, sq_nonneg (13*s-5)]

end

end LargeKT.Barrier

