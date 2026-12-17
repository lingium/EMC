module

public import FixT.TruncHigh

/-! Two univariate endpoint tests on the low-variance interval. -/

@[expose] public section
open Real Set

namespace FixT.Trunc
noncomputable section

variable {r A B y : ℝ}

theorem exp_quarter (_hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    exp y ≤ 1 + y + 55/100*y^2 := by
  have hh := mul_le_mul_of_nonneg_left (exp_ratio (-y)) (exp_pos y).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hh
  have ht : 0 < num (-y)/den (-y) := div_pos (by unfold num;linarith) (den_pos _)
  apply le_of_mul_le_mul_right _ ht
  apply hh.trans
  rw [← mul_div_assoc,le_div_iff₀ (den_pos _),num,den]
  linarith only [mul_le_mul_of_nonneg_right hy' (sq_nonneg y),sq_nonneg y]

def tinyCheck (r A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ (r+1/4)*B ≤ 14/10*(A+B/4) ∧
    positiveQuad (r^2-A) (2*r-A-B) (1-B-55/100*(A+B/4)) (1/4)

theorem tiny_compare (h : tinyCheck r A B) (hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    A+B*y < (r+y)^2*exp (-y) := by
  obtain ⟨ha,hb,_,hp⟩ := h
  rw [exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)]
  have ha' : 0 ≤ A+B*y := by positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_quarter hy hy') ha')
  linarith only [hp.eval hy hy',
    mul_le_mul_of_nonneg_left hy' (show 0 ≤ B*y^2 by positivity)]

def ratioExp (d r A B y : ℝ) := exp (y-d)*(A+B*y)/(r+y)^2

def ratioFirst (d r A B y : ℝ) :=
  exp (y-d)*(((r+y)-2)*(A+B*y)+(r+y)*B)/(r+y)^3
def ratioSecond (d r A B y : ℝ) :=
  exp (y-d)*((((r+y)-2)^2+2)*(A+B*y)+2*B*(r+y)*(r+y-2))/(r+y)^4

theorem ratio_deriv (d r A B : ℝ) (hy : 0 < r+y) :
    HasDerivAt (ratioExp d r A B) (ratioFirst d r A B y) y := by
  have h := hasDerivAt_id' y
  have he := (h.sub_const d).exp.mul ((h.const_mul B).const_add A)
  convert he.div ((h.const_add r).pow 2) (by change (r+y)^2 ≠ 0; positivity) using 1
  · rfl
  unfold ratioFirst
  norm_num
  field_simp
  ring

theorem ratio_second (d r A B : ℝ) (hy : 0 < r+y) :
    HasDerivAt (ratioFirst d r A B) (ratioSecond d r A B y) y := by
  have h := hasDerivAt_id' y
  have hh := h.const_add r
  have hd := ((hh.sub_const 2).mul ((h.const_mul B).const_add A)).add (hh.mul_const B)
  convert ((h.sub_const d).exp.mul hd).div (hh.pow 3) (by change (r+y)^3 ≠ 0; positivity) using 1
  · rfl
  unfold ratioSecond
  norm_num
  field_simp
  ring

theorem ratio_positive (d : ℝ) (hr : 0 ≤ r) (h : tinyCheck r A B) (hy : 1/4 ≤ y) :
    0 ≤ ratioSecond d r A B y := by
  obtain ⟨ha,hb,h₁,_⟩ := h
  have hl : 0 ≤ r+y := by linarith
  have hy₀ : 0 < y := by linarith
  have hp : 0 < A+B*y := by positivity
  have hh : B*(r+y) ≤ (14/10)*(A+B*y) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left hy hb.le]
  have hs := pow_le_pow_left₀ (mul_nonneg hb.le hl) hh 2
  refine div_nonneg (mul_nonneg (exp_pos _).le ?_) (by positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero]
  linarith only [hs, sq_nonneg ((r+y-2)*(A+B*y)+B*(r+y)),sq_nonneg (A+B*y)]

theorem ratio_endpoints {d a b c : ℝ} (hr : 0 ≤ r) (h : tinyCheck r A B) (hc : c ≤ 0)
    (hy : 1/4 ≤ y) (hy' : y ≤ 72/100)
    (hl : ratioExp d r A B (1/4) < a + b*(1/4) + c*(1/4)^2)
    (hu : ratioExp d r A B (72/100) < a + b*(72/100) + c*(72/100)^2) :
    ratioExp d r A B y < a+b*y+c*y^2 := by
  let F := fun x => a+b*x+c*x^2-ratioExp d r A B x
  let G := fun x => b+2*c*x-ratioFirst d r A B x
  let H := fun x => 2*c-ratioSecond d r A B x
  have hd (x) (hx : x ∈ Icc (1/4:ℝ) (72/100)) : HasDerivAt F (G x) x := by
    have hx' : 0 < r+x := by linarith [hx.1]
    have hi := hasDerivAt_id' x
    have hf := ((hi.const_mul b).const_add a).add ((hi.pow 2).const_mul c)
    convert hf.sub (ratio_deriv d r A B hx') using 1
    unfold G
    norm_num
    ring
  have he (x) (hx : x ∈ Icc (1/4:ℝ) (72/100)) : HasDerivAt G (H x) x := by
    have hx' : 0 < r+x := by linarith [hx.1]
    convert (((hasDerivAt_id' x).const_mul (2*c)).const_add b).sub (ratio_second d r A B hx') using 1
    simp [H]
  have hh (x) (hx : x ∈ Icc (1/4:ℝ) (72/100)) : H x ≤ 0 := by
    unfold H
    linarith only [hc,ratio_positive d hr h hx.1]
  have ht := above_endpoints hd he hh ⟨hy,hy'⟩
  exact sub_pos.mp ((lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)).trans_le ht)

end
end FixT.Trunc
