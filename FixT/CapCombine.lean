module

public import FixT.CapLimit

/-! Eliminate the variance between the two estimates. The coefficients
are identified before substituting any particular value of s. -/

@[expose] public section
namespace FixT
noncomputable section
namespace Cap

def slack (g _C r m η b l B : ℝ) :=
  (m-1/4)*(b*l-g*η) + 6/5*η*(5/4+B/2-(1+g)*m+r*l-3/10-3/10*g*(1-(1+g)*η))

def slope (g C r l : ℝ) := 2*(1+g)*(5/4)-1-g*C-chi₀ g+l*(1-g^2)*r

def combine (g C r l a B z U S : ℝ) :=
  let h := (5:ℝ)/4
  let d := 1-g^2
  slope g C r (1/5)*z +
    d*(2*h*d*r*a*l-a*capPi g-(1-g*r)*(l*((1+g)*h^2+B*h)+7/10*B^2/4)) +
    g*(1+C)*(d*S-g*(d*U*l-z))

set_option maxHeartbeats 1500000 in
theorem identify (g b c C r a β η : ℝ) :
    let m := β+C*η
    let l := 1-a
    let B := (1-c)*capMu g C m
    sectionValue g b c C r a β η =
      combine g C r l a B (Z g b C r a β η) (C-(C-1)*(g*r)) (slack g C r m η b l B) := by
  dsimp only [sectionValue,combine,Z,jointVar,capMu,capPi,chi₀,slope,slack]
  ring

theorem eliminate {g C r l a B z U S v : ℝ}
    (hg : 0 < g) (hu : g ≤ 1/3) (hc : 0 < C) (hc' : (1+g)*(1+C) ≤ 3)
    (hr : 0 < r) (hep : 0 ≤ 1-g*r) (hl : 1/5 ≤ l) (hl' : l ≤ 7/10)
    (hv : 0 ≤ v) (hZ : z ≤ (1-g^2)*v)
    (h : g*(1+C)*(S-g*(U*l-v)) ≤
      (1-g*r)*l*((1+g)*(5/4)^2+B*(5/4)+B^2/4)-2*(5/4)*(1-g^2)*r*a*l+a*capPi g-
      slope g C r l*v) :
    combine g C r l a B z U S ≤ 0 := by
  have hd : 0 ≤ 1-g^2 := by nlinarith
  have h₁ : 0 ≤ slope g C r (1/5) := by
    unfold slope chi₀
    have hx : 0 ≤ 3*g-(g*C) := by nlinarith
    linarith only [hx,hu,hg,mul_nonneg hd hr.le,pow_nonneg hg.le 3]
  have h₂ : 0 ≤ slope g C r l - slope g C r (1/5) := by
    unfold slope
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hd) hr.le]
  unfold combine
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left h hd,
    mul_le_mul_of_nonneg_left hZ (add_nonneg h₁ (show 0 ≤ g^2*(1+C) by positivity)),
    mul_nonneg hd (mul_nonneg h₂ hv),
    mul_nonneg (mul_nonneg hd hep) (mul_nonneg (sub_nonneg.mpr hl') (sq_nonneg B))]

end Cap

namespace Chain.Peak
variable {s : ℕ} {b : Chain s} (k : Peak b)

theorem polynomial_le (hs : 3 ≤ s) (hu : Upper s) (hm : 1/4 ≤ b.m) (hl : b.ell ≤ 7/10) :
    Cap.sectionValue (p s) (baseMass s) (1-x s) (odds s) (rho s) b.a k.β k.η ≤ 0 := by
  let g := p s
  let C := odds s
  let B := capB s b.m
  let r := rho s
  let S := Cap.slack g C r b.m k.η (baseMass s) b.ell B
  have hg : 0 < g := (probs hs).1
  have hg' : g ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hc : 0 < C := odds_pos hs
  have hep : 0 ≤ 1-g*r := by
    rw [show 1-g*r = _ from (mass_ratio hs).symm]
    exact mul_nonneg (LogComparison.group_pos hs).2.le (LogComparison.group_pos hs).1.le
  have hh := k.square_limit hs hu hm
  have h₁ : (1+odds s)*(baseMass s*b.ell) = (1-g*r)*b.ell := by
    rw [← mul_assoc,mul_comm (1+odds s),mass_ratio hs]
  have h₂ : (1/p s-p s)*(p s*rho s*b.ell) = (1-g^2)*r*b.ell := by
    unfold g r
    have := (probs hs).1
    field_simp
  have h₃ : p s*rho s*b.ell/p s = rho s*b.ell := by
    have := (probs hs).1
    field_simp
  unfold capLeft capRight at hh
  dsimp only at hh
  rw [h₃,h₁,show 2*(5/4)*(1/p s-p s)*(p s*rho s*b.ell) =
    2*(5/4)*((1-g^2)*r*b.ell) by rw [mul_assoc,h₂],h₂] at hh
  rw [Cap.identify]
  rw [← k.identity hs,sub_sub_cancel,← (C_param hs).1]
  apply Cap.eliminate (v := b.v) hg hg' hc (odds_bound hs) (rho_pos hs) hep
    (b.uniform_mass hs hu).le hl (b.v_range hs).1 (k.score_z hs hu)
  change g*(1+C)*(S-g*(secondParam s*b.ell-b.v)) ≤ _
  dsimp only [S,B,Cap.slack,Cap.slope,capB,r,g,C,ell] at hh ⊢
  linarith only [hh]

end Chain.Peak
end
end FixT
