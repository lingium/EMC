module

public import FixT.CoarseLimit

/-! A small nonmiddle mass forces the most negative weight below half that mass. -/

@[expose] public section
open Real
namespace FixT
noncomputable section

private theorem root_loss {g κ : ℝ} (hg : 0 < g) (hu : g ≤ 1/8)
    (hk : 61/100*(7/5*g) ≤ κ) : g*(1+g)*√κ/4 ≤ 11/100*κ := by
  have hp : 0 ≤ κ := by linarith
  have hh : (g*(1+g))^2 ≤ (44/100)^2*κ := by
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+g) (show 1+g ≤ 9/8 by linarith) 2
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg g),hk,hg,
      mul_le_mul_of_nonneg_right hu hg.le]
  have h₂ : g*(1+g) ≤ 44/100*√κ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow (44/100),Real.sq_sqrt hp]
    exact hh
  linarith only [mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg κ),Real.sq_sqrt hp]

private def side (l y : ℝ) :=
  5/3*y*(1-y-5/42*l) + 915/1000*l*(89/100-108/100*l-y)

private theorem small_contradiction {l y m g : ℝ} (hl : 0 < l) (hu : l ≤ 1/5)
    (hg : 7/5*g ≤ l) (hy : y ≤ 1-l) (hm : l/2 ≤ m) (he : 5/3*y ≤ m)
    (h : m*(1-y-g/6)+915/1000*l*(89/100-108/100*l-y) ≤ l) : False := by
  have hp : 0 ≤ 1-y-g/6 := by linarith
  have h₁ : l < side l (3/10*l) := by
    unfold side
    linarith only [hl,mul_le_mul_of_nonneg_left hu hl.le]
  have h₂ : l < side l (1-l) := by
    unfold side
    linarith only [hl,mul_le_mul_of_nonneg_left hu hl.le]
  rcases le_total y (3/10*l) with hle | hle
  · linarith only [h,mul_le_mul_of_nonneg_right hm hp,hl,
      mul_le_mul_of_nonneg_left hu hl.le,mul_le_mul_of_nonneg_left hg hl.le,
      mul_le_mul_of_nonneg_left hle hl.le]
  have h₃ : side l y ≤ l := by
    unfold side
    linarith only [h,mul_le_mul_of_nonneg_right he hp,
      mul_le_mul_of_nonneg_right hg (show 0 ≤ y by linarith)]
  unfold side at h₁ h₂ h₃
  rcases le_total 0 (5/3*(1-y-3/10*l-5/42*l)-915/1000*l) with hh | hh
  · linarith only [h₁,h₃,mul_nonneg (sub_nonneg.mpr hle) hh]
  have h₄ : 5/3*(1-y-(1-l)-5/42*l)-915/1000*l ≤ 0 := by linarith
  linarith only [h₂,h₃,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) h₄]

namespace Chain
variable {s : ℕ} (b : Chain s)

theorem small_m (hs : 8 ≤ s) (hu : Upper s) (hl : b.ell ≤ 1/5) : b.m < b.ell/2 := by
  have hs' : 3 ≤ s := by omega
  have hpos := b.ell_pos
  have hmass : 7/5*p s < b.ell := by simpa only [ite_eq_right (show ¬s ≤ 7 by omega)] using b.lower_mass hs'
  have hg := (probs hs').1
  have hg' : p s ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  by_contra! hm
  obtain ⟨k⟩ := has_peak hs' (show 0 < b.m by linarith)
  obtain ⟨hη,hβ,_,hc⟩ := k.bounds hs'
  have he : 5/3*k.η ≤ b.m := (mul_le_mul_of_nonneg_right (odds_wide hs).2.2.1 k.eta_nonneg).trans hc
  have hy : k.η ≤ 1-b.ell := by
    unfold ell
    linarith only [hη,mul_nonneg hg.le k.beta_nonneg]
  let κ := x (s+1)*b.ell + p s*k.β
  let ι := b.a - k.η - p s*k.β
  have hx : 61/100 ≤ x (s+1) := by
    rw [show x (s+1) = 1-baseMass s by simp [baseMass,x]]
    linarith only [high_parameter_mass hs]
  have hk : 61/100*b.ell ≤ κ := (mul_le_mul_of_nonneg_right hx hpos.le).trans
    (le_add_of_nonneg_right (mul_nonneg hg.le k.beta_nonneg))
  have hu' : p s*k.β ≤ 8/100*b.ell := by
    have h₁ : x (s+1) ≤ 64/100 := by linarith [Cap.density_ceiling hs']
    have h₂ := hβ.trans (mul_le_mul_of_nonneg_right h₁ hpos.le)
    linarith only [mul_le_mul_of_nonneg_left h₂ hg.le,mul_le_mul_of_nonneg_right hg' hpos.le]
  have hi : 89/100-108/100*b.ell-k.η ≤ ι-11/100 := by unfold ι ell at *; linarith
  have hh := root_loss hg hg' ((mul_le_mul_of_nonneg_left hmass.le (by norm_num : (0:ℝ) ≤ 61/100)).trans hk)
  have h₀ : 61/100*b.ell*(89/100-108/100*b.ell-k.η) ≤
      max 0 (κ*ι - p s*(1+p s)*√κ/4) := by
    rcases le_total (89/100-108/100*b.ell-k.η) 0 with hh' | hh'
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh').trans (le_max_left ..)
    apply le_max_of_le_right
    linarith only [hh,mul_le_mul_of_nonneg_right hk hh',
      mul_le_mul_of_nonneg_left hi (show 0 ≤ κ by linarith)]
  apply small_contradiction hpos hl hmass.le hy hm he
  have h := k.joint_score hs hu
  dsimp only at h
  unfold κ ι at h₀
  linarith only [h,h₀]

end Chain
end
end FixT
