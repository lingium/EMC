module

public import FixT.TruncMixedPolynomial

/-! Checking the final mixed margins with scalar coefficients. -/

@[expose] public section
namespace FixT.Enclosure.Row
noncomputable section

def curvature (A : Row) := A.c - |A.d| - |A.e|

def curved (A : Row) : Prop :=
  0 < A.curvature ∧ A.b^2 < 4*A.curvature*(A.a-A.r)
instance (A : Row) : Decidable A.curved := by unfold curved;infer_instance

theorem Holds.curved_positive {X y : ℝ} {A : Row} (hx : |X| ≤ 1)
    (hy : Holds X y A) (h : A.curved) : 0 < y := by
  have hd : 0 < (A.curvature : ℝ) := Int.cast_pos.mpr h.1
  have he : (A.b:ℝ)^2 < 4*A.curvature*(A.a-A.r) := by exact_mod_cast h.2
  have hq : 0 < (A.a:ℝ) - A.r + X*A.b + A.curvature*X^2 := by
    apply pos_of_mul_pos_right _ hd.le
    linarith only [he,sq_nonneg ((A.b:ℝ)+2*A.curvature*X)]
  have h₁ : |X*(A.e:ℝ)| ≤ (|A.e|:ℤ) := by
    rw [abs_mul,Int.cast_abs]; exact mul_le_of_le_one_left (abs_nonneg _) hx
  have h₂ : |X*((A.d:ℝ)+X*A.e)| ≤ (|A.d|:ℤ)+(|A.e|:ℤ) := by
    rw [abs_mul,Int.cast_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ((abs_add_le ..).trans (add_le_add le_rfl h₁))
  have h₃ := (abs_le.mp h₂).1
  apply pos_of_mul_pos_right _ pos.le
  have hs := (abs_le.mp hy).1
  unfold curvature at hq
  push_cast only [Int.cast_sub] at hq
  unfold val at hs
  linarith only [hq,hs,mul_le_mul_of_nonneg_right h₃ (sq_nonneg X)]

end
end FixT.Enclosure.Row

namespace FixT.Trunc.Many
noncomputable section

def width : ℝ := 81/200

def checkDiff (P : Quadratic) : Prop :=
  0 < P.t ∧ 0 < P.t+width*P.l/2 ∧ 0 < P.t+width*P.l+width^2*P.q

def checkB (P : Fifth) : Prop :=
  0 < P.a ∧ 0 < P.a+width*P.b/4 ∧ 0 < P.a+width*P.b/2+width^2*P.c/6 ∧
  0 < P.a+3*width*P.b/4+width^2*P.c/2+width^3*P.d/4 ∧
  0 < P.a+width*P.b+width^2*P.c+width^3*P.d+width^4*P.e

def checkV (P : Fifth) : Prop :=
  let u := P.c+33/100*P.d
  0 < -P.d ∧ 0 < P.e+33/100*P.f ∧ 0 < P.e-3/40*P.f ∧
    0 < P.a-9/10000*u ∧ 0 < 3/50*u+P.b ∧ 0 < 3/50*u-P.b

def lowCheck (P : Mix) (a y : ℝ) :=
  (43/100+y)^2*num (-y/2)^2 - P.raw y (43/100) a P.n * den (-y/2)^2

def lowTests (P : Mix) : Prop :=
  0 < -P.smallDiv (43/100) P.n ∧ 0 < lowCheck P 0 (31/50) ∧
    0 < lowCheck P (1/10) 0 ∧ 0 < lowCheck P (1/10) (31/50)

theorem checkDiff.positive {P : Quadratic} (h : checkDiff P) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ width) : 0 < P.val x := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  have hw : 0 < width := by norm_num [width]
  have hu := sub_nonneg.mpr hx'
  have hs : 0 < (width-x)^2*P.t+x^2*(P.t+width*P.l+width^2*P.q) := by
    rcases hx.eq_or_lt with he|he
    · rw [← he,sub_zero]; positivity
    positivity
  apply pos_of_mul_pos_right _ (sq_nonneg width)
  unfold Quadratic.val
  linarith only [hs,mul_nonneg (mul_nonneg hx hu) h₁.le]

theorem checkB.positive {P : Fifth} (h : checkB P) (hf : P.f = 0) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ width) : 0 < P.val x := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  have hw : 0 < width := by norm_num [width]
  have hu := sub_nonneg.mpr hx'
  have hs : 0 < (width-x)^4*P.a+x^4*(P.a+width*P.b+width^2*P.c+width^3*P.d+width^4*P.e) := by
    rcases hx.eq_or_lt with he|he
    · rw [← he,sub_zero]; positivity
    positivity
  apply pos_of_mul_pos_right _ (pow_nonneg hw.le 4)
  rw [Fifth.val,hf]
  linarith only [hs,mul_nonneg (show 0 ≤ x*(width-x)^3 by positivity) h₁.le,
    mul_nonneg (show 0 ≤ x^2*(width-x)^2 by positivity) h₂.le,
    mul_nonneg (show 0 ≤ x^3*(width-x) by positivity) h₃.le]

theorem checkV.positive {P : Fifth} (h : checkV P) {x : ℝ} (hx : -3/40 ≤ x)
    (hx' : x ≤ 33/100) : 0 < P.val x := by
  let u := P.c+33/100*P.d
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hh : 0 < P.e+x*P.f := by
    rcases le_total 0 P.f with he|he
    · linarith only [h₃,mul_le_mul_of_nonneg_right hx he]
    linarith only [h₂,mul_le_mul_of_nonpos_right hx' he]
  have hc : u ≤ P.c+x*P.d := by unfold u; linarith only [mul_le_mul_of_nonpos_right hx' (by linarith : P.d ≤ 0)]
  have hu : 0 < u := by unfold u; linarith only [h₅,h₆]
  have ht : 0 < P.a+P.b*x+u*x^2 := by
    change 0 < P.a-9/10000*u at h₄
    change 0 < 3/50*u+P.b at h₅
    change 0 < 3/50*u-P.b at h₆
    rcases le_total 0 x with hn|hn
    · linarith only [h₄,mul_nonneg h₅.le hn,mul_nonneg hu.le (sq_nonneg (x-3/100))]
    linarith only [h₄,mul_nonpos_of_nonneg_of_nonpos h₆.le hn,mul_nonneg hu.le (sq_nonneg (x+3/100))]
  unfold Fifth.val
  linarith only [ht,mul_le_mul_of_nonneg_right hc (sq_nonneg x),mul_nonneg hh.le (pow_nonneg (sq_nonneg x) 2)]

end
end FixT.Trunc.Many
