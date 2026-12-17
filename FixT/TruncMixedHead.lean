module

public import FixT.TruncMixedLow

/-! From the two univariate certificates to strict comparisons at the
endpoints of the negative variance interval. -/

@[expose] public section
open Real
namespace FixT.Trunc.Many
noncomputable section

variable {s : ℕ} {g y w a : ℝ}

theorem H_bounds (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y) (hy' : y ≤ 41/40) :
    let w := 41/40-y;
    -1/40 ≤ H g w ∧ H g w ≤ 405/1000 ∧ H g w ≤ gamma g*(1-y) := by
  have hw : 0 ≤ 41/40-y := by linarith
  have hh : 0 ≤ gammaMin g := by unfold gammaMin;nlinarith
  have hl : 0 ≤ gammaMax g := by unfold gammaMax;nlinarith
  have hm : gammaMax g ≤ 1 := by unfold gammaMax;nlinarith
  obtain ⟨h₁,h₂⟩ := gamma_bounds hg hu
  unfold H
  dsimp only
  refine ⟨by linarith only [mul_nonneg hw hh,hm],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ((h₁.trans h₂).trans hm) hw,hl,hy]
  · linarith only [mul_le_mul_of_nonneg_left h₁ hw,h₂]

theorem den_num (hl : -1/40 ≤ w) (hu : w ≤ 405/1000) :
    0 < num w ∧ den w ≤ 104/100*num w := by
  unfold num den
  constructor
  · linarith
  nlinarith

theorem product_gap (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y) (hy' : y ≤ 41/40) :
    (26/100-8/5*(41/40-y)^2)*g*negMax g ≤ T₀ g y*(mid-z₀ g y) := by
  let w := 41/40-y
  have hw : 0 ≤ w := by unfold w;linarith
  have hv : w ≤ 405/1000 := by unfold w;linarith
  have hn : 0 < negMax g := by unfold negMax;linarith
  have hq : 8/5*g*negMax g ≤ 46/1000 := by
    unfold negMax
    linarith only [hu,sq_nonneg (g-1/7)]
  have hh := (z_bounds hg hu hy (by linarith)).2
  rw [show (1025:ℝ)/1000 = 41/40 by norm_num] at hh
  have h₁ : 1/2*(405/1000-w) ≤ T₀ g y := by
    have hh' : 1/2 ≤ 7/10-96/10*g^2 := by nlinarith
    unfold w T₀
    linarith only [mul_le_mul_of_nonneg_right hh' (sub_nonneg.mpr hy)]
  apply le_trans _ (mul_le_mul h₁ hh (by change 0 ≤ 49/1000+1125/10000*w; positivity)
    (t_bounds hg hu hy))
  have hx : 0 ≤ 405/1000-w := sub_nonneg.mpr hv
  change (26/100-8/5*w^2)*g*negMax g ≤ 1/2*(405/1000-w)*(49/1000+1125/10000*w)
  have hr := mul_le_mul_of_nonneg_right hq (mul_nonneg hx (by positivity : 0 ≤ 405/1000+w))
  linarith only [hr,hx,mul_nonneg hx hw,mul_pos hg hn]

theorem neg_increase (hs : 7 ≤ s) (y r u : ℝ)
    (_hn : 0 < num u) (hD : den u ≤ 104/100*num u) :
    let P := data s
    (P.phi y r 0 P.n - P.phi y r 0 0)*den u ≤ 26/100*P.g*P.n*num u := by
  let P := data s
  have hb := blend_bound hs
  have hg : 0 < P.g := g_pos hs
  have hu : P.g ≤ 1/7 := (g_range hs).2
  have hp : 0 < P.n := by change 0 < negMax P.g;unfold negMax;linarith
  have hq : 0 < baseMass s := (LogComparison.group_pos (by omega : 3 ≤ s)).2
  have h₀ : 2*P.h ≤ 1 := by linarith only [show P.h ≤ 1/2 from hb.2.1]
  have h₁ : P.c*P.L 0 ≤ baseMass s * P.g/4 := by
    unfold Mix.L
    have h : P.c*(1-P.g^2) ≤ baseMass s := hb.2.2.2
    linarith only [mul_le_mul_of_nonneg_right h hg.le]
  have h₂ := mul_le_mul h₀ h₁ (mul_nonneg hb.2.2.1.le (coeff_nonneg hs 0 (le_refl _)))
    (by norm_num)
  have he : P.phi y r 0 P.n - P.phi y r 0 0 ≤ P.g*P.n/4 := by
    unfold Mix.phi
    rw [show P.bi = _ from mass_factor hs,← sub_mul,← div_eq_mul_inv,div_le_iff₀ hq]
    unfold Mix.raw
    linarith only [mul_le_mul_of_nonneg_right h₂ hp.le]
  dsimp only
  apply (mul_le_mul_of_nonneg_right he (den_pos u).le).trans
  change P.g*P.n/4*den u ≤ 26/100*P.g*P.n*num u
  linarith only [mul_le_mul_of_nonneg_left hD (mul_pos hg hp).le]

theorem base_compare (hs : 7 ≤ s) (hy : 62/100 ≤ y) (hy' : y ≤ 41/40) :
    let P := data s
    let r := rad P.g y
    let h := H P.g (41/40-y)
    P.phi y r (1/10) 0 ≤ P.phi y r 0 0 ∧
      P.phi y r 0 0*den h < (P₀ P.g y+T₀ P.g y*z₀ P.g y)*num h ∧
      P.phi y r 0 P.n*den h < (P₀ P.g y+T₀ P.g y*mid)*num h := by
  let P := data s
  let w := 41/40-y
  have hw : 0 ≤ w := by unfold w;linarith
  have hw' : w ≤ width := by unfold w width;linarith
  have hd := (certify_diff hs).positive hw hw'
  have hf : P.coeffB.f = 0 := by simp [Mix.coeffB,Mix.testB,diffPoly]
  have hb := (certify_base hs).positive hf hw hw'
  rw [Mix.gapDiff_identity,show 41/40-w = y by unfold w;ring] at hd
  rw [Mix.gapB_identity,Mix.gapB] at hb
  rw [show 41/40-w = y by unfold w;ring] at hb
  have hg : 0 < P.g := g_pos hs
  have hu : P.g ≤ 1/7 := (g_range hs).2
  obtain ⟨h₀,h₁,_⟩ := H_bounds hg hu hy hy'
  obtain ⟨hp,hq⟩ := den_num h₀ h₁
  have hn : 0 < P.n := by change 0 < negMax P.g;unfold negMax;linarith
  have he := neg_increase hs y (rad P.g y) _ hp hq
  have hk := mul_le_mul_of_nonneg_right (product_gap hg hu hy hy') hp.le
  dsimp only
  unfold P w at *
  simp only [Mix.n] at he hb hn ⊢
  exact ⟨(sub_pos.mp hd).le,by linarith only [hb, mul_nonneg (mul_nonneg (mul_nonneg hg.le hn.le) (sq_nonneg (41/40-y))) hp.le],
    by linarith only [hb,he,hk]⟩

end
end FixT.Trunc.Many
