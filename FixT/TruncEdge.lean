module

public import FixT.TruncCalculus

/-! A cubic minus the product of an exponential and an affine function. -/

@[expose] public section
open Real Set
namespace FixT.Trunc
noncomputable section

structure Gap where
  p₀ : ℝ
  p₁ : ℝ
  p₂ : ℝ
  p₃ : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ

def expTop (a u : ℝ) := if u < 0 then u*expLo 16 a else u / expLo 16 (-a)

theorem expTop_bound {a : ℝ} (hl : -16 ≤ a) (hu : a ≤ 16) (u : ℝ) :
    exp a*u ≤ expTop a u := by
  have ht : -(↑(16:ℕ):ℝ) ≤ a := by norm_num;exact hl
  have ht' : a ≤ (↑(16:ℕ):ℝ) := by norm_num;exact hu
  rw [expTop,mul_comm]
  split
  · exact mul_le_mul_of_nonpos_left (exp_lower (by decide) ht).2 (by linarith)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (exp_upper (by decide) ht') (by linarith)

namespace Gap
variable (P : Gap)

def val (x : ℝ) :=
  P.p₀+P.p₁*x+P.p₂*x^2+P.p₃*x^3 - exp (P.a+P.b*x)*(P.u+P.v*x)

def first (x : ℝ) :=
  P.p₁ + 2*P.p₂*x + 3*P.p₃*x^2 - exp (P.a+P.b*x)*(P.b*(P.u+P.v*x)+P.v)
def second (x : ℝ) :=
  2*P.p₂ + 6*P.p₃*x - exp (P.a+P.b*x)*(P.b^2*(P.u+P.v*x)+2*P.b*P.v)
def third (x : ℝ) :=
  6*P.p₃ - exp (P.a+P.b*x)*(P.b^3*(P.u+P.v*x)+3*P.b^2*P.v)
def fourth (x : ℝ) :=
  -exp (P.a+P.b*x)*(P.b^2*(P.b^2*(P.u+P.v*x)+4*P.b*P.v))

theorem deriv_val (x : ℝ) : HasDerivAt P.val (P.first x) x := by
  have h := hasDerivAt_id' x
  have hd := (((h.const_mul P.p₁).const_add P.p₀).add ((h.pow 2).const_mul P.p₂)).add
    ((h.pow 3).const_mul P.p₃)
  have he := ((h.const_mul P.b).const_add P.a).exp.mul ((h.const_mul P.v).const_add P.u)
  convert hd.sub he using 1
  · rfl
  unfold first
  norm_num
  ring

theorem deriv_first (x : ℝ) : HasDerivAt P.first (P.second x) x := by
  have h := hasDerivAt_id' x
  have hd := ((h.const_mul (2*P.p₂)).const_add P.p₁).add ((h.pow 2).const_mul (3*P.p₃))
  have he := ((h.const_mul P.b).const_add P.a).exp.mul
    ((((h.const_mul P.v).const_add P.u).const_mul P.b).add_const P.v)
  convert hd.sub he using 1
  · rfl
  unfold second
  norm_num
  ring

theorem deriv_second (x : ℝ) : HasDerivAt P.second (P.third x) x := by
  have h := hasDerivAt_id' x
  have hd := (h.const_mul (6*P.p₃)).const_add (2*P.p₂)
  have he := ((h.const_mul P.b).const_add P.a).exp.mul
    ((((h.const_mul P.v).const_add P.u).const_mul (P.b^2)).add_const (2*P.b*P.v))
  convert hd.sub he using 1
  · rfl
  unfold third
  norm_num
  ring

theorem deriv_third (x : ℝ) : HasDerivAt P.third (P.fourth x) x := by
  have h := hasDerivAt_id' x
  have he := ((h.const_mul P.b).const_add P.a).exp.mul
    ((((h.const_mul P.v).const_add P.u).const_mul (P.b^3)).add_const (3*P.b^2*P.v))
  convert he.const_sub (6*P.p₃) using 1
  · rfl
  unfold fourth
  norm_num
  ring

def A := P.p₀ - expTop P.a P.u
def B := P.p₁ - expTop P.a (P.b*P.u+P.v)
def C := P.p₂ - expTop P.a (P.b^2*P.u/2+P.b*P.v)
def D := P.p₀+P.p₁+P.p₂+P.p₃ - expTop (P.a+P.b) (P.u+P.v)

def safe : Prop :=
  -16 ≤ P.a ∧ P.a ≤ 16 ∧ -16 ≤ P.a+P.b ∧ P.a+P.b ≤ 16 ∧
  0 ≤ P.u ∧ 0 ≤ P.u+P.v ∧ 0 ≤ P.b*P.v ∧
    positiveQuad P.A P.B (min P.C (P.D-P.A-P.B)) 1

theorem positive (hc : P.safe) {x : ℝ} (hx : x ∈ Icc 0 1) : 0 < P.val x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,hp⟩ := hc
  have hm (a) (ha : a ∈ Icc 0 1) (b) (hb : b ∈ Icc 0 a) :
      min (P.second 0) (P.second a) ≤ P.second b := by
    apply above_endpoints (fun t _ => P.deriv_second t) (fun t _ => P.deriv_third t) _ hb
    intro t ht
    have hu : 0 ≤ P.u+P.v*t := by
      linarith only [mul_nonneg h₅ (sub_nonneg.mpr (ht.2.trans ha.2)), mul_nonneg h₆ ht.1]
    unfold fourth
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le)
      (mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (sq_nonneg _) hu)
        (by linarith only [h₇])))
  have hA : P.A ≤ P.val 0 := by
    simp only [val,A,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0)]
    exact sub_le_sub le_rfl (expTop_bound h₁ h₂ _)
  have hB : P.B ≤ P.first 0 := by
    simp only [first,B,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sub_le_sub le_rfl (expTop_bound h₁ h₂ _)
  have hC : 2*P.C ≤ P.second 0 := by
    simp only [second,C,mul_zero,add_zero]
    linarith only [expTop_bound h₁ h₂ (P.b^2*P.u/2+P.b*P.v)]
  have hD : P.D ≤ P.val 1 := by
    simp only [D,val,one_pow,mul_one]
    exact sub_le_sub le_rfl (expTop_bound h₃ h₄ _)
  apply (hp.eval hx.1 hx.2).trans_le
  apply quadratic_minorant (fun t _ => P.deriv_val t) (fun t _ => P.deriv_first t) hm hA hB _ _ hx
  · linarith only [min_le_left P.C (P.D-P.A-P.B),hC]
  · linarith only [min_le_right P.C (P.D-P.A-P.B),hD]

end Gap
end
end FixT.Trunc
