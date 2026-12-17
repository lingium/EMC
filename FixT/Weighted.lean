module

public import FixT.Quartic

/-! The same polynomial is evaluated on all three levels. -/

@[expose] public section
namespace FixT.Quartic
noncomputable section

structure Params where
  g : ℝ
  C : ℝ
  α : ℝ
  β : ℝ
  δ : ℝ
  j : ℝ
  Ω : ℝ
  lambda : ℝ
  z₀ : ℝ
  sM : ℝ
  θ : ℝ
  κ : ℝ := 0

namespace Params

variable (P : Params)

def H := P.g*(1-P.g)/2
def A := 1+P.H
def k := f P.β P.δ P.j
def R₀ := 2*P.δ*(P.α+P.g*P.C)+P.Ω*P.A^2+P.κ*P.C
def R₁ := 2*P.δ*(P.α+P.z₀+P.g*(1+P.C)+P.k)+P.Ω*P.A^2+P.κ*(1+P.C)
def h := P.lambda*P.z₀ - 2/(1+P.C)*((P.α+P.z₀+P.k)*P.β-P.Ω*P.A*(P.z₀+P.H)+P.R₁*P.j)
def K := P.k^2+P.R₁*P.j^2-P.z₀*(2*P.α+P.z₀+P.g*(1-P.g)*(1+P.C))-P.Ω*(P.z₀+P.H)^2
def m := P.α*P.β+P.C*P.h/2-P.sM/2
def M := P.m^2/P.R₀
def a₀ := P.α+P.H*P.C
def a₁ := P.α+P.z₀+P.H*(P.C+1)+P.Ω*(P.z₀+P.H)
def l₀ := P.lambda*(P.C+P.θ*(1-P.g))/2+P.Ω*P.A
def l₁ := P.lambda*(P.C+1)/2+P.Ω*P.A

def poly (y z J B K M : ℝ) :=
  (z+P.α+f P.β P.δ y)^2+P.Ω*(z-P.A*y+P.H*J)^2-P.α^2*B+P.K*K+P.M*M+
    (P.C+J)*(P.g*(1-P.g)*z+P.h*y+(2*P.g*P.δ+P.κ)*y^2) -
    P.lambda*(P.C+J+P.θ*(1-P.g)*M)*y*z-P.sM*M*y

def lowGeometry (η ω₂ : ℝ) := Geometry P.β P.δ P.Ω 0 P.R₀ (-P.m/P.R₀) P.a₀ P.l₀ η ω₂
def highGeometry (η ω₂ : ℝ) := Geometry P.β P.δ P.Ω P.k P.R₁ P.j P.a₁ P.l₁ η ω₂

theorem middle_identity (hr : 0 < P.R₀) (y z : ℝ) :
    P.poly y z 0 1 0 1 = form P.β P.δ P.Ω 0 P.R₀ (-P.m/P.R₀) P.a₀ P.l₀ y z := by
  have h₁ : P.R₀*((y- -P.m/P.R₀)^2) = P.R₀*y^2+2*P.m*y+P.M := by
    unfold M
    field_simp
    ring
  rw [form,h₁,poly]
  unfold a₀ l₀ R₀ m H f
  ring

theorem high_identity (hc : 0 < 1+P.C) (y z : ℝ) :
    P.poly y z 1 1 1 0 = form P.β P.δ P.Ω P.k P.R₁ P.j P.a₁ P.l₁ y (z-P.z₀) := by
  have he : (1+P.C)*P.h =
      (1+P.C)*P.lambda*P.z₀ - 2*((P.α+P.z₀+P.k)*P.β-P.Ω*P.A*(P.z₀+P.H)+P.R₁*P.j) := by
    rw [h,mul_sub,← mul_assoc (1+P.C) (2/(1+P.C)),mul_div_cancel₀ _ hc.ne']
    ring
  have h₂ : (1+P.C)*P.h*y = ((1+P.C)*P.lambda*P.z₀ -
      2*((P.α+P.z₀+P.k)*P.β-P.Ω*P.A*(P.z₀+P.H)+P.R₁*P.j))*y := by rw [he]
  unfold poly form K a₁ l₁
  unfold R₁ H f at *
  linarith only [h₂]

def penalty (z : ℝ) :=
  let d := max 0 (P.z₀-z)
  let r := lossDenom P.R₁ P.δ P.z₀
  2*max 0 (lossValue P.a₁ P.l₁ P.β P.δ P.j)*d +
    max 0 (lossSlope P.β P.δ P.j P.l₁ ^ 2/r - (3/4+P.Ω))*d^2

structure Valid : Prop where
  hc : 0 < 1+P.C
  noise : 0 ≤ P.Ω
  low : ∃ η ω₂, P.lowGeometry η ω₂
  high : ∃ η ω₂, P.highGeometry η ω₂
  radius : 0 < lossDenom P.R₁ P.δ P.z₀

theorem Valid.middle {P : Params} (h : P.Valid) (y : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ P.poly y z 0 1 0 1 := by
  obtain ⟨η,ω₂,hh⟩ := h.low
  unfold lowGeometry at hh
  rw [P.middle_identity hh.radius]
  exact hh.nonneg hz _

theorem Valid.upper {P : Params} (h : P.Valid) (y : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    -P.penalty z ≤ P.poly y z 1 1 1 0 := by
  obtain ⟨η,ω₂,hh⟩ := h.high
  unfold highGeometry at hh
  rw [P.high_identity h.hc]
  rcases le_total P.z₀ z with hm | hm
  · simpa [penalty,max_eq_left (sub_nonpos.mpr hm)] using hh.nonneg (sub_nonneg.mpr hm) y
  have hd := sub_nonneg.mpr hm
  rw [penalty,max_eq_right hd,← neg_sub P.z₀ z]
  apply le_trans _ (shortfall hh.delta h.radius hd (sub_le_self _ hz) P.β P.Ω P.a₁ P.l₁ P.j y)
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0 (lossValue P.a₁ P.l₁ P.β P.δ P.j)) hd
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right 0
    (lossSlope P.β P.δ P.j P.l₁ ^ 2/lossDenom P.R₁ P.δ P.z₀ - (3/4+P.Ω))) (sq_nonneg (P.z₀-z))
  linarith only [h₁,h₂]

end Params
end
end FixT.Quartic
