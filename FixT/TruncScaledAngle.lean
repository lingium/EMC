module

public import FixT.TruncMixedHigh

/-! Undoing the square-root rescaling of the mixed angular bound. -/

@[expose] public section
open Real
namespace FixT.Trunc.Many
noncomputable section

namespace Mix
variable (P : Mix)

def rotation (r a : ℝ) : Angle :=
  let z := sqrt P.g
  ⟨r,(2/5)/z,P.l/z,z*m r,P.η,z*P.ω,P.g*P.u*P.bu,(31/50)*a⟩

structure Good : Prop where
  pos : 0 < P.g
  upper : P.g ≤ 1/7
  unit : 0 < P.U
  weighted : P.bu = (P.c*P.U)⁻¹

variable {P}

theorem Good.lpos (hp : P.Good) : 0 < P.l := by
  unfold l
  linarith only [hp.upper]

theorem Valid (hp : P.Good) (r : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (P.rotation r a).Valid := by
  have hg := hp.pos
  have hz := sqrt_pos.mpr hg
  have hv : 0 < 1+121/100*P.g := by positivity
  constructor
  · exact div_pos (by norm_num) hz
  · exact div_pos hp.lpos hz
  · exact mul_nonneg (by linarith only [hp.upper]) (inv_nonneg.mpr hv.le)
  · exact mul_nonneg hz.le (mul_nonneg (by norm_num) (inv_nonneg.mpr hv.le))
  · change P.η^2 + (sqrt P.g*P.ω)^2 = 1
    rw [mul_pow,sq_sqrt hg.le,η,ω,f]
    field_simp
    ring
  · exact mul_nonneg (by norm_num) ha

theorem cut_ok (hp : P.Good) {r : ℝ} (hr : 31/200 + 18/10*P.g ≤ r) (a : ℝ) :
    (P.rotation r a).m/(P.rotation r a).l ≤ (P.rotation r a).r := by
  have hg := hp.pos
  have hz := sqrt_pos.mpr hg
  have hl := hp.lpos
  have h₁ : P.g*m r ≤ r*P.l := by
    unfold m l
    linarith only [hr,mul_nonneg hg.le (by linarith : 0 ≤ r)]
  change sqrt P.g*m r/(P.l/sqrt P.g) ≤ r
  rw [div_div_eq_mul_div,div_le_iff₀ hl,mul_right_comm,← sq, sq_sqrt hg.le]
  exact h₁

theorem cut_angle (hp : P.Good) (r a : ℝ) :
    (P.rotation r a).α = P.α ∧ (P.rotation r a).cut = P.r' a r := by
  have hz := sqrt_pos.mpr hp.pos
  have h₁ : (P.rotation r a).α = P.α := by
    change sqrt P.g*P.ω*((2/5)/sqrt P.g) = 2/5*P.ω
    field_simp
  exact ⟨h₁,by rw [Angle.cut,h₁];change r-P.α*((31/50)*a) = _;unfold r';ring⟩

theorem eval_d (hp : P.Good) (r a : ℝ) :
    (P.rotation r a).d = sqrt P.g * P.B a r := by
  have hz := sqrt_pos.mpr hp.pos
  have he : P.g/sqrt P.g = sqrt P.g := by
    rw [div_eq_iff hz.ne',← sq,sq_sqrt hp.pos.le]
  rw [Angle.d,(cut_angle hp r a).2]
  simp only [rotation,B]
  linear_combination -(P.u*P.bu/5)*he

theorem eval_h (hp : P.Good) (r a : ℝ) :
    (P.rotation r a).h = P.h := by
  have hz := sqrt_pos.mpr hp.pos
  have he : 1-P.η = P.g*P.ω*(11/10) := by
    rw [η,ω,f]
    have hg := hp.pos
    field_simp
    ring
  simp only [Angle.h,rotation,he,h,α]
  field_simp
  rw [sq_sqrt hp.pos.le]
  ring

theorem eval_loss (hp : P.Good) (r a : ℝ) :
    (P.rotation r a).loss = P.a₁ a r := by
  have hz := sqrt_pos.mpr hp.pos
  rw [Angle.loss,(cut_angle hp r a).1]
  simp only [rotation,a₁,li]
  rw [div_div_eq_mul_div,mul_right_comm (sqrt P.g),← sq,sq_sqrt hp.pos.le,
    div_div_eq_mul_div,div_pow,mul_pow,sq_sqrt hp.pos.le]
  ring

theorem eval_y (hp : P.Good) (r a : ℝ) :
    (P.rotation r a).coefficient P.g (P.c*P.U) P.c = P.Y a r := by
  have hz := sqrt_pos.mpr hp.pos
  have hg := hp.pos
  have hh : ((2/5)/sqrt P.g-P.l/sqrt P.g)^2 = 4/25*(841/400*P.g) := by
    rw [← sub_div,div_pow,sq_sqrt hg.le,l]
    field_simp
    ring
  rw [Angle.coefficient,Angle.slope,eval_h hp,eval_d hp,(cut_angle hp r a).2]
  simp only [rotation,hh]
  rw [div_pow,sq_sqrt hg.le,← mul_sub,← mul_assoc (P.l/sqrt P.g),div_mul_cancel₀ _ hz.ne',Y,u]
  field_simp
  ring

def rem (P : Mix) (a : ℝ) := P.g^2*(1-a)*P.ui^2*P.R₂ a

theorem eval_x (hp : P.Good) (r a : ℝ) :
    (P.rotation r a).intercept (P.bₐ a) (P.ρ*(1-a)*P.ui) (P.rem a) +
      (P.rotation r a).loss * P.a₂ a = P.X a r := by
  have hz := sqrt_pos.mpr hp.pos
  have hg := hp.pos
  rw [Angle.intercept,Angle.bias,(cut_angle hp r a).2,eval_loss hp,eval_d hp]
  simp only [rotation]
  rw [mul_pow (sqrt P.g),mul_pow (sqrt P.g),sq_sqrt hg.le,
    div_pow,sq_sqrt hg.le]
  unfold X rem
  field_simp
  ring

theorem eval_shift (P : Mix) (a : ℝ) :
    P.a₂ a = shiftCost P.g P.c P.U (31/50) a := by
  unfold a₂ shiftCost ridge Q di ui u
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem summary (hp : P.Good) (y r a n : ℝ) :
    let A := P.rotation r a
    A.bound P.g (P.c*P.U) P.c (P.bₐ a) (P.ρ*(1-a)*P.ui) (P.rem a) (P.L a*n)
      (A.expense P.g P.c P.U (31/50) a) y = P.raw y r a n := by
  dsimp only
  rw [Angle.bound,Angle.expense,ite_eq_right (by norm_num : (31:ℝ)/50 ≠ 0),
    ← eval_shift, eval_x hp, eval_y hp, eval_h hp,raw]
  ring

end Mix

theorem data_good {s : ℕ} (hs : 7 ≤ s) : (data s).Good := by
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨hh,_,_⟩ := many_unit hs
  have hc : (1-x s)⁻¹ = 1+odds s := by
    have := c_pos (by omega : 3 ≤ s)
    rw [odds];field_simp;ring
  refine ⟨hg,hu,?_,?_⟩
  · rw [Mix.U,Mix.ε,show (data s).ρ = rho s from (rho_eq hs).symm]
    exact (by linarith only [hh] : 0 < unit s)
  rw [Mix.bu,Mix.ui,show (data s).c = 1-x s by rfl,mul_inv,hc]
  rfl

end
end FixT.Trunc.Many
