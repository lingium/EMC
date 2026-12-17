module

public import FixT.SpreadPivot

/-! The two short scalar comparisons in the tail-spread estimate. -/

@[expose] public section

open FixT.Trunc
namespace FixT.Spread
noncomputable section

variable {s : ℕ} {g a θ R M₀ v : ℝ}

theorem score_bound (hs : 10 ≤ s) (ha : 0 ≤ a) :
    a*(1-22/100*p s-7/4*a) ≤ level s*a-control s a a := by
  obtain ⟨hg,hu⟩ := small_bias hs
  have hm : (factor s*a-a)/p s = cost s*a := by
    unfold factor;field_simp;ring
  have hp := (cost_bounds hs).2
  obtain ⟨h₁,h₂,_⟩ := factor_bounds hs
  have he := odds_cap hs
  have hpos : 0 < factor s := by linarith
  have hprod : (1+p s)*factor s^2*odds (s+1) ≤
      (11/10)*(1175/1000)^2*(7/4) :=
    mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ hpos.le h₂ 2)
      (sq_nonneg _) (by norm_num)) he.2 he.1.le (by norm_num)
  unfold control
  rw [hm]
  linarith only [mul_le_mul_of_nonneg_right (level_lower hs) ha,
    mul_le_mul_of_nonneg_right hp (sq_nonneg a),
    mul_le_mul_of_nonneg_left hprod (mul_nonneg hg.le ha),
    mul_le_mul_of_nonneg_right hu (mul_nonneg hg.le ha),mul_nonneg hg.le ha]

private def cubicGap (g R : ℝ) :=
  (128/100*(1-22/100*g-7*g*R/16)-683/1000-(1-39/10*g)*(27/100)^2)*
    (1/4+735/1000*R) - 8/100*(3*R+224/100)

private theorem cubic_positive (hg : 0 ≤ g) (hu : g ≤ 1/10) (hl : 4/5 ≤ R) (hr : R ≤ 11/4) :
    0 < cubicGap g R := by
  have hh (g : ℝ) (h : 0 ≤ g) (h₁ : 0 < cubicGap g (4/5)) (h₂ : 0 < cubicGap g (11/4)) :
      -cubicGap g R < 0 := by
    refine (endpoints (f := fun x => -cubicGap g x) hl hr ?_).trans_lt
      (max_lt (neg_neg_of_pos h₁) (neg_neg_of_pos h₂))
    unfold cubicGap
    linarith only [mul_nonneg (mul_nonneg h (sub_nonneg.mpr hl)) (sub_nonneg.mpr hr)]
  have h₁ := hh 0 le_rfl (by norm_num [cubicGap]) (by norm_num [cubicGap])
  have h₂ := hh (1/10) (by norm_num) (by norm_num [cubicGap]) (by norm_num [cubicGap])
  have h₃ := endpoints (f := fun x => -cubicGap x R) hg hu (by unfold cubicGap;exact le_of_eq (by ring))
  exact neg_neg_iff_pos.mp (h₃.trans_lt (max_lt h₁ h₂))

theorem mass_small (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hl : a*(978/1000-7/4*a) ≤ v) (h : max (1/4) θ*a + 735/1000*v < 8/100) :
    a < 1/10 := by
  have h₁ := (add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) ha) le_rfl).trans_lt h
  have h₂ : a ≤ 32/100 := by linarith
  by_contra! he
  linarith only [h₁,hl,h₂,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h₂),he]

theorem pivot_large (hg : 0 ≤ g) (hu : g ≤ 1/10) (ha : 0 ≤ a) (hl : 4/5 ≤ R) (hr : R ≤ 11/4)
    (hM : 1-22/100*g-7/4*a-7/16*g*R ≤ M₀)
    (h₄ : 2/3*M₀^3 ≤ 3*(a*R)+(1-39/10*g)*max θ (26/100)^2)
    (h : max (1/4) θ*a+735/1000*(a*R) < 8/100) :
    27/100 < θ := by
  have h₁ := (add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) ha) le_rfl).trans_lt h
  have ha' : a ≤ 1/10 := by nlinarith
  have hm : 0 ≤ M₀ := by nlinarith [mul_le_mul_of_nonneg_left hr hg]
  have hc : 128/100*M₀-683/1000 ≤ 2/3*M₀^3 := by
    linarith only [mul_nonneg (sq_nonneg (M₀-4/5)) (by linarith : 0 ≤ M₀+8/5)]
  by_contra! hθ
  have hsq := pow_le_pow_left₀ (show 0 ≤ max θ (26/100) from
    (by norm_num : (0:ℝ) ≤ 26/100).trans (le_max_right ..))
    (max_le hθ (by norm_num)) 2
  have he : 128/100*(1-22/100*g-7*g*R/16)-683/1000-(1-39/10*g)*(27/100)^2 ≤
      a*(3*R+224/100) := by
    linarith only [hM,hc,h₄,mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 1-39/10*g)]
  have hp := cubic_positive hg hu hl hr
  unfold cubicGap at hp
  linarith only [hp,mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ 1/4+735/1000*R),
    mul_le_mul_of_nonneg_right h₁.le (by linarith : 0 ≤ 3*R+224/100)]

private def finalGap (g θ : ℝ) :=
  735/1000*θ*(84/100*(1-θ)+g*(22/10*θ-6/10))+
    ((4*g-55/100)*θ-g/4)*(1/10)-8/100*(1+4*g)

private theorem final_positive (hg : 0 ≤ g) (hu : g ≤ 1/10)
    (hl : 27/100 ≤ θ) (hr : θ ≤ 64/100) : 0 < finalGap g θ := by
  have hh (g : ℝ) (h : g ≤ 1/10) (h₁ : 0 < finalGap g (27/100)) (h₂ : 0 < finalGap g (64/100)) :
      -finalGap g θ < 0 := by
    refine (endpoints (f := fun x => -finalGap g x) hl hr ?_).trans_lt
      (max_lt (neg_neg_of_pos h₁) (neg_neg_of_pos h₂))
    unfold finalGap
    linarith only [mul_nonneg (mul_nonneg (show 0 ≤ 84/100-22/10*g by linarith)
      (sub_nonneg.mpr hl)) (sub_nonneg.mpr hr)]
  have h₁ := hh 0 (by norm_num) (by norm_num [finalGap]) (by norm_num [finalGap])
  have h₂ := hh (1/10) le_rfl (by norm_num [finalGap]) (by norm_num [finalGap])
  have h₃ := endpoints (f := fun x => -finalGap x θ) hg hu (by unfold finalGap;exact le_of_eq (by ring))
  exact neg_neg_iff_pos.mp (h₃.trans_lt (max_lt h₁ h₂))

theorem final_comparison (hg : 0 ≤ g) (hu : g ≤ 1/10) (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hl : 27/100 ≤ θ) (hr : θ ≤ 64/100)
    (h : θ*(84/100*(1-θ)+g*(22/10*θ-6/10)-21/10*a) ≤ (1+4*g)*v+g*a/3) :
    8/100 ≤ max (1/4) θ*a+735/1000*v := by
  rw [max_eq_right (by linarith : 1/4 ≤ θ)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+4*g)
  have hp := final_positive hg hu hl hr
  unfold finalGap at hp
  have ht : 0 ≤ θ := by linarith
  have hneg : (4*g-55/100)*θ-g/4 ≤ 0 := by nlinarith
  linarith only [hp,mul_le_mul_of_nonpos_left ha' hneg,h,mul_nonneg ht ha,mul_nonneg hg ha]

end
end FixT.Spread
