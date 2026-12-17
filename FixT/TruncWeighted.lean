module

public import FixT.TruncDeficit
public import FixT.Quartic

/-!
# Specialisation of the weighted quartic to the truncation argument

The variables v and n here are unnormalised and n is the contribution
from the decreasing coordinates. All limits in this file have already
been taken. The only input from the quartic argument is the inequality
for the actual positive and negative contributions.
-/

@[expose] public section
namespace FixT.Trunc
noncomputable section

structure Weighted where
  g : ℝ
  b : ℝ
  c : ℝ
  C : ℝ
  ρ : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  j : ℝ
  r : ℝ
  lam : ℝ

namespace Weighted
variable (W : Weighted)

def k := W.β*W.j + W.γ*W.j^2
def R₀ := 2*W.γ*(W.α+W.g*W.C)
def R₁ := 2*W.γ*(W.α+W.g*(1+W.C)+W.k)
def H := -2*W.c*((W.α+W.k)*W.β+W.R₁*W.j)
def h₀ := W.α*W.β + W.C*W.H/2
def K := W.k^2 + W.R₁*W.j^2
def M := W.h₀^2/W.R₀
def eps := W.g*W.ρ
def U := 1-9/10*W.eps
def V := W.C+(1-W.C)*W.eps
def ρ₀ := (1-W.g^2)*W.ρ
def E := W.ρ^2 - W.g*(1-W.g)*W.ρ*W.eps - W.g^3*W.eps^2
def N := 2*W.γ*(1-W.g)*W.r^2*(1+W.g+W.r*W.β) -
  fourthFactor W.g * W.γ^2*W.r^4/4
def negSlope := W.lam*W.r*(1-W.g^2)^2 - (1+W.g)*W.N
def negCost (χ a : ℝ) := W.lam*W.r*(1-W.g^2)*χ + W.negSlope * W.C*a/(1+W.C*W.g^2)
def posLin := 2*W.γ*(1-W.g)*(1+W.g+W.β)
def posQuad := W.γ^2*(1-4*W.g+W.g^2)
def posCost (w : ℝ) := W.posLin*w + W.posQuad*w^2
def tangent := W.posLin + (W.posQuad+min W.posQuad 0)*W.U

def value (a v n pp pn M₀ : ℝ) :=
  let ℓ := 1-a
  let σ := v+(W.r^2-1)*n
  let τ := v+(W.r-1)*n
  ℓ*(W.b*W.α^2 + (1-W.b)*W.K + W.g^3*W.V -
    (2*W.α+W.g*(1-W.g)*W.C)*W.ρ + W.E*ℓ) + M₀*a +
    (1+W.g*(1-W.g)-W.g^3)*v + (2*W.β-W.lam*W.C+W.H)*τ +
    (W.β^2+2*W.γ*(W.α+W.g*W.C-W.ρ₀*ℓ))*σ + 3*W.γ^2*σ^2 + pp*(v-n) + pn*n

/-- Form before multiplying by the nonmiddle mass. Here w and n have
been divided by 1-a, as in the weighted expectation formula. -/
def expectation (a w n pp pn : ℝ) :=
  let ℓ := 1-a
  let s₁ := w+(W.r-1)*n
  let s₂ := w+(W.r^2-1)*n
  W.b*W.α^2+(1-W.b)*W.K+W.M*a/ℓ+W.g^3*W.V-
    (2*W.α+W.g*(1-W.g)*W.C)*W.ρ+W.E*ℓ +
    (1+W.g*(1-W.g)-W.g^3)*w+(2*W.β-W.lam*W.C+W.H)*s₁+
    (W.β^2+2*W.γ*(W.α+W.g*W.C-W.ρ₀*ℓ))*s₂+3*W.γ^2*ℓ*s₂^2+
    pp*(w-n)+pn*n

variable {a v n pp pn M₀ : ℝ}

theorem of_expectation (ha : a < 1)
    (he : 0 ≤ W.expectation a (v/(1-a)) (n/(1-a)) pp pn) :
    0 ≤ W.value a v n pp pn W.M := by
  have hp := sub_pos.mpr ha
  apply (mul_nonneg hp.le he).trans_eq
  unfold expectation value
  field_simp
  ring

theorem value_mono (ha : 0 ≤ a) (hn : 0 ≤ n) (hv : n ≤ v)
    {pp' pn' M' : ℝ} (hp : pp ≤ pp') (hm : pn ≤ pn') (hM : M₀ ≤ M') :
    W.value a v n pp pn M₀ ≤ W.value a v n pp' pn' M' := by
  unfold value
  linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_right hm hn,mul_le_mul_of_nonneg_right hM ha]

/-- The two geometry tests use the squared radii, so a rational witness suffices. -/
def geometry : Prop :=
  Quartic.Geometry W.β W.γ 0 0 W.R₀ (-W.h₀/W.R₀)
    (W.α+W.g*(1-W.g)/2*W.C) (W.lam*(W.C+1-W.g)/2) (3/5) (16/25) ∧
  Quartic.Geometry W.β W.γ 0 W.k W.R₁ W.j
    (W.α+W.g*(1-W.g)/2*(1+W.C)) (W.lam*(1+W.C)/2) (3/5) (16/25)

/-- Coefficient of the negative rate after the deletion estimate. -/
theorem negative_price {m η χ Γ : ℝ} (hC : 0 ≤ W.C)
    (hlam : 0 ≤ W.lam*W.r) (hN : 0 ≤ W.N) (hn : 0 ≤ W.negSlope)
    (hm : 0 ≤ m) (hm' : m ≤ 1/4) (he : (1+W.C*W.g^2)*η ≤ a)
    (hd : (1+W.g)*W.C*η ≤ m)
    (hΓ : -(1-W.g^2)*(χ+(1-W.g^2)*W.C*η) ≤ Γ) :
    2*W.γ*(1-W.g)*W.r^2*(1+W.g+W.r*W.β)*(-m) +
      W.γ^2*(1-4*W.g+W.g^2)*W.r^4*m^2 - W.lam*W.r*Γ ≤ W.negCost χ a := by
  have h₁ : (1-4*W.g+W.g^2)*m^2 ≤ fourthFactor W.g*m/4 := by
    have hn : 0 ≤ fourthFactor W.g := le_max_right ..
    have hmax : 1-4*W.g+W.g^2 ≤ fourthFactor W.g := le_max_left ..
    linarith only [mul_le_mul_of_nonneg_right hmax (sq_nonneg m),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm' hm) hn]
  have h₂ : W.negSlope*W.C*η ≤ W.negSlope*W.C*a/(1+W.C*W.g^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hn hC)]
  rw [negCost]
  apply le_trans _ (add_le_add le_rfl h₂)
  unfold negSlope
  have h₃ := mul_le_mul_of_nonneg_left hd hN
  unfold N at h₃ ⊢
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg W.γ)
    (pow_nonneg (show 0 ≤ W.r^2 from sq_nonneg _) 2)),mul_le_mul_of_nonneg_left hΓ hlam]

theorem tangent_bound {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ W.U) :
    W.posCost w ≤ W.posCost W.U - W.tangent*(W.U-w) := by
  unfold posCost tangent
  rcases le_total W.posQuad 0 with h|h
  · rw [min_eq_left h]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (W.U-w))]
  rw [min_eq_right h]
  linarith only [mul_nonneg (mul_nonneg h hw) (sub_nonneg.mpr hw')]

theorem joint_price {w Γ ξ ζ : ℝ} (hw : 0 ≤ w) (hw' : w ≤ W.U)
    (hl : 0 ≤ W.lam) (hL : 0 ≤ W.tangent) (hζ : 0 < ζ) (hΓ : max 0 (ξ*a - ζ*(W.U-w)) ≤ Γ) :
    W.posCost w - W.lam*Γ ≤ W.posCost W.U - ξ*min W.lam (W.tangent/ζ)*a := by
  let m := min W.lam (W.tangent/ζ)
  have hm : m*ζ ≤ W.tangent := (le_div_iff₀ hζ).mp (min_le_right ..)
  have hm' : m ≤ W.lam := min_le_left ..
  have h₀ : 0 ≤ Γ := (le_max_left ..).trans hΓ
  have h₁ : ξ*a-ζ*(W.U-w) ≤ Γ := (le_max_right ..).trans hΓ
  have hs : 0 ≤ m := le_min hl (div_nonneg hL hζ.le)
  change _ ≤ W.posCost W.U - ξ*m*a
  linarith only [W.tangent_bound hw hw',mul_le_mul_of_nonneg_left h₁ hs,
      mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hw'),mul_le_mul_of_nonneg_right hm' h₀]

end Weighted
end
end FixT.Trunc
