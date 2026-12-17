module

public import FixT.SmallMass

/-! The variance estimate in the regime s ≥ 8 and ℓ ≤ 1/5. -/

@[expose] public section
namespace FixT
noncomputable section
variable {s : ℕ}

theorem mass_ratio (hs : 3 ≤ s) :
    baseMass s*(1+odds s) = 1-p s*rho s := by
  rw [rho,mul_div_cancel₀ _ (probs hs).1.ne',sub_sub_cancel]

theorem small_shift_penalty (hs : 8 ≤ s) {h : ℝ} (hh : 123/100 ≤ h) :
    shiftPenalty (p s) (odds s) h ≤ 31/100 * (p s)^2 * h := by
  have hs' : 3 ≤ s := by omega
  have hg := (probs hs').1
  have hg' : p s ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hc := (odds_wide hs).1
  have hu := (LogComparison.simple_ranges (show 4 ≤ s by omega)).2.2.1
  have hC : (odds s-(1+p s)/2)^2 ≤ (122/100:ℝ)^2 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h₁ : 0 < 1-p s/(4*h) :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < 4*h)).mpr (by linarith))
  have h₂ : 1 ≤ (1+p s)*(1-p s/(4*h)) := by
    rw [mul_sub,mul_one,← mul_div_assoc,le_sub_comm,div_le_iff₀ (by linarith : 0 < 4*h)]
    nlinarith
  have h₃ : (odds s-(1+p s)/2)^2 ≤
      31/100*h*(4*(1+p s)*(1-p s/(4*h))) := by
    linarith only [hC,hh,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ h by linarith)]
  rw [shiftPenalty,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (p s))]

namespace Chain
variable (b : Chain s)

def w := b.v/b.ell

theorem w_eq : b.w*b.ell = b.v := div_mul_cancel₀ _ b.ell_pos.ne'

theorem w_lower (hs : 8 ≤ s) (hu : Upper s) (hl : b.ell ≤ 1/5) :
    odds s*b.a ≤ b.w := by
  let g := p s
  let C := odds s
  let r := rho s
  let l := b.ell
  have hs' : 3 ≤ s := by omega
  have hp : 0 < g := (probs hs').1
  have hC : 154/100 ≤ C := (odds_wide hs).1
  have hc : 0 < C := odds_pos hs'
  have hg : g ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hr : 46/100*g ≤ r := rho_linear (by omega)
  have h₁ : 0 ≤ b.a - g^2 := by
    have hh : b.a + l = 1 := add_sub_cancel .. 
    change l ≤ 1/5 at hl
    nlinarith
  have h₂ : C * (46/100*g) - C*g^2*2 - g*(1+g)/4 ≥ 0 := by
    have h₃ : g*2 ≤ 25/100 := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos hc hp).le,
      mul_le_mul_of_nonneg_right hC hp.le,mul_le_mul_of_nonneg_left hg hp.le,hp]
  have hv := b.score_floor hs' hu
  have hp' := b.ell_pos
  have he₁ : (1+C)*x (s+1) = C+g*r := (C_param hs').2
  have he₂ : (1+C)*baseMass s = 1-g*r := (mul_comm ..).trans (mass_ratio hs')
  have hh : C*b.a*l ≤ b.v := by
    have hsl := second_le hs'
    have hxl := mul_nonneg hp.le (rho_pos hs').le
    have hv' := (b.v_range hs').1
    unfold scoreCeiling at hv
    change 0 < l at hp'
    change 0 ≤ g*r at hxl
    change secondParam s ≤ C at hsl
    dsimp only [g,C,r,l] at *
    linarith only [hv,congrArg (fun y => y*b.ell*(b.a-p s^2)) he₁,
      congrArg (fun y => y*p s*(1+p s)*b.ell) he₂,
      mul_le_mul_of_nonneg_right h₂ hp'.le,
      mul_nonneg (sq_nonneg (p s)) hv',
      mul_nonneg (probs hs').1.le (sq_nonneg (rho s*b.ell)),
      mul_le_mul_of_nonneg_right hsl (mul_nonneg (sq_nonneg (p s)) hp'.le),
      mul_le_mul_of_nonneg_left hr (mul_nonneg hc.le hp'.le),
      mul_nonneg (mul_nonneg hxl hp'.le) h₁,
      mul_nonneg (mul_nonneg hxl hp'.le) (by positivity : 0 ≤ p s*(1+p s))]
  exact (le_div_iff₀ b.ell_pos).mpr hh

theorem w_high (hs : 8 ≤ s) (hu : Upper s) (hl : b.ell ≤ 1/5) : 123/100 ≤ b.w := by
  have hC := (odds_wide hs).1
  have ha : 8/10 ≤ b.a := by unfold ell at hl; linarith
  exact le_trans (by nlinarith) (b.w_lower hs hu hl)

end Chain
end
end FixT
