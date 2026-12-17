module

public import FixT.SmallVariance

/-! The mass off the middle level stays uniformly positive. -/

@[expose] public section
namespace FixT
noncomputable section

private def splitGap (g l : ℝ) :=
  ((1-(1+g)*l)*(171/100-136/100*g) - 1-l/2+(65/100+5/100*l)*g)*l -
    (1-l)*g*(25/100+56/100*g)

private theorem splitGap_pos {g l : ℝ} (hp : 0 < g) (hu : g ≤ 1/8)
    (hl : 7/5*g < l) (hh : l ≤ 1/5) : 0 < splitGap g l := by
  have h₁ : 0 < splitGap g (7/5*g) := by
    unfold splitGap
    have h₁ := mul_le_mul_of_nonneg_right hu hp.le
    have h₂ := pow_nonneg hp.le 3
    have h₃ := sq_nonneg (g^2)
    linarith only [hp,h₁,h₂,h₃]
  have h₂ : 0 < splitGap g (1/5) := by
    unfold splitGap
    linarith only [hu,mul_le_mul_of_nonneg_right hu hp.le]
  have h₃ : 0 ≤ (1+g)*(171/100-136/100*g)+1/2-5/100*g := by nlinarith
  have h₄ := mul_nonneg h₃ (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hh))
  apply pos_of_mul_pos_right (a := 1/5-7/5*g) _ (by linarith)
  have h₅ := mul_nonneg (sub_nonneg.mpr hh) h₁.le
  have h₆ := mul_pos (sub_pos.mpr hl) h₂
  unfold splitGap at h₅ h₆ ⊢
  linarith only [mul_nonneg (show 0 ≤ 1/5-7/5*g by linarith) h₄,h₅,h₆]

theorem Chain.uniform_mass {s : ℕ} (b : Chain s) (hs : 3 ≤ s) (hu : Upper s) :
    1/5 < b.ell := by
  by_cases hs' : s ≤ 7
  · unfold ell; linarith [(b.mass_small hs hs').1]
  have hs₈ : 8 ≤ s := by omega
  by_contra! hl
  have hm := b.small_m hs₈ hu hl
  have hw := b.w_high hs₈ hu hl
  have hlow := b.w_lower hs₈ hu hl
  have hv := b.variance_limit hs hu (show 1 ≤ b.w by linarith)
  have hpen := small_shift_penalty hs₈ hw
  have hC := (odds_wide hs₈).2.1
  have hg := (probs hs).1
  have hg' : p s ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs₈)
  have hr : 45/100*p s ≤ (1-p s^2)*rho s := by
    have hh := rho_linear (show 4 ≤ s by omega)
    have h₁ : 0 ≤ 1-p s^2 := by nlinarith
    have h₂ : p s^2 ≤ 1/64 := by nlinarith
    linarith only [hg,mul_le_mul_of_nonneg_left hh h₁,mul_le_mul_of_nonneg_right h₂ hg.le]
  have hweights : (1+odds s)*baseMass s ≤ 1 := by
    rw [mul_comm,mass_ratio hs]; exact sub_le_self _ (mul_nonneg hg.le (rho_pos hs).le)
  have hℓ := b.ell_pos
  have hw' : 0 < b.w := by linarith
  have ha := b.a_nonneg hs
  dsimp only at hv
  rw [← b.w_eq,chi_quarter hs₈] at hv
  have hsum : (1+p s)*b.w*b.ell + 45/100*p s*b.ell*(b.ell+2*b.a) ≤
      (1+p s*odds s+(1-p s)*b.ell/2+p s/4)*b.ell +
        b.a*p s*(25/100+56/100*p s) := by
    apply (mul_le_mul_iff_right₀ hw').mp
    have h₁ := mul_le_mul_of_nonneg_left hweights
      (by positivity : 0 ≤ (1+p s)*b.w^2*b.ell)
    have h₂ := mul_le_mul_of_nonneg_right hr
      (by positivity : 0 ≤ b.ell*b.w*(b.ell+2*b.a))
    have h₃ := mul_le_mul_of_nonneg_right hm.le
      (show 0 ≤ (1-p s)*b.w*b.ell from mul_nonneg
        (mul_nonneg (by linarith) hw'.le) hℓ.le)
    linarith only [hv,h₁,h₂,h₃,mul_le_mul_of_nonneg_left hpen ha,
      show 0 ≤ p s^3*b.w*b.ell by positivity]
  have hgap := splitGap_pos hg hg'
    (show 7/5*p s < b.ell by simpa only [ite_eq_right hs'] using b.lower_mass hs) hl
  have hsub : 0 ≤ 1-(1+p s)*b.ell := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hC (mul_nonneg hsub hℓ.le)
  have h₀ := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (1+p s)*b.ell)
  unfold splitGap at hgap
  rw [show b.a = 1-b.ell by unfold Chain.ell; ring] at hsum h₀
  linarith only [hgap,hh,hsum,h₀]

end
end FixT
