module

public import FixT.JumpVariance

/-! The variance interval of Appendix B.6. The extra upper margin for four
colours comes from the conditional variance at the marked point. -/

@[expose] public section
namespace FixT.Heavy
noncomputable section
variable {s : ℕ} {b : Chain s}

private theorem four_cost {β η m : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 32/100)
    (hm : 1/4 ≤ m) (hid : m = β+5/4*η) (hb : β ≤ 1/2*(1-η)) :
    (1-η-β/3)/8 ≤ 3/4*(β+(5/4)^2*η)-m^2 := by
  rw [show β = m-5/4*η by linarith]
  rcases le_total m (1/2) with h|h
  · linarith only [hη,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h),hm,h]
  have h₁ : m ≤ 74/100 := by linarith
  have h₂ : 4/3*(m-1/2) ≤ η := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁),h,h₁,h₂]

theorem upper_four {b : Chain 3} (hu : Upper 3) (h : HeavyCase 3 b) (k : b.Peak) :
    b.v ≤ (secondParam 3-1/24)*b.ell := by
  have hv := limit_cost (by decide) k
  have he := (peak_bounds (by decide) hu h k).2.2
  have hm := k.identity (by decide)
  have hd := k.bounds (by decide)
  have hb := Cap.secant_domain (s := 3) (by decide) hd.2.1 hd.1 (show k.η ≤ 1 by
    norm_num [Data.eta,input] at he;linarith)
  have ha := hd.1
  norm_num [Data.eta,input,p,odds,x,q,Cap.z] at he hb ha hm hv
  have hh := four_cost k.eta_nonneg (by linarith) h.mass hm (by linarith)
  unfold Chain.ell at hv ⊢
  linarith only [hh,hv,ha]

theorem v_upper (hs : 3 ≤ s) (hu : Upper s) (h : HeavyCase s b) (k : b.Peak) :
    b.v ≤ (input s).wH*b.ell := by
  rcases hs.eq_or_lt with hs|hs
  · subst s
    have he : (input 3).wH = secondParam 3 - 1/24 := by
      rw [(C_param (by decide : 3 ≤ 3)).1]; rfl
    rw [he];exact upper_four hu h k
  rw [Data.wH,data_big hs]
  exact (b.v_range hs.le).2.trans (mul_le_mul_of_nonneg_right (second_le hs.le) b.ell_pos.le)

def lowerTest (s : ℕ) (m l : ℝ) :=
  (odds s*rho s-p s^2*secondParam s)*l + m*(odds s-(1-p s^2)*((1-p s)*m+chiMax s))

theorem at_ends (hs : 3 ≤ s) (hu : Upper s) (h : HeavyCase s b) (k : b.Peak) :
    (1-p s^2)*(input s).vL ≤ lowerTest s (1/4) b.ell ∧
    (1-p s^2)*(input s).vL ≤ lowerTest s 1 b.ell := by
  have ha := (peak_bounds hs hu h k).2.1
  rcases hs.eq_or_lt with he|he
  · subst s
    norm_num [input,Data.aH] at ha
    unfold Chain.ell
    norm_num [lowerTest,Data.vL,secondParam,chiMax,input,p,q,odds,rho,baseMass,x,max_def]
    constructor <;> linarith
  have hl : 1/2 ≤ b.ell := by
    rw [Data.aH,data_big he] at ha
    change b.a ≤ 1/2 at ha
    unfold Chain.ell;linarith
  let g := p s
  let C := odds s
  have hp : 0 < g := (probs hs).1
  have hg : g ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he)
  have hc : Bernstein.lineLo g ≤ C := (LogComparison.simple_ranges he).1.le
  have hcl : 0 < Bernstein.lineLo g := by unfold Bernstein.lineLo;linarith
  have hcr : 0 < C := odds_pos hs
  have h₀ : g*Bernstein.lineLo g*(46/100-g)/2 ≤ (C*rho s-g^2*secondParam s)*b.ell := by
    have h₁ := mul_le_mul_of_nonneg_left (rho_linear he) hcr.le
    have h₂ := mul_le_mul_of_nonneg_left (second_le hs) (sq_nonneg g)
    have h₃ := mul_le_mul_of_nonneg_right hc (show 0 ≤ g*(46/100-g) by nlinarith)
    have h₄ : g*Bernstein.lineLo g*(46/100-g) ≤ C*rho s-g^2*secondParam s := by
      unfold g C at *
      linarith only [h₁,h₂,h₃]
    have h₅ : 0 ≤ g*Bernstein.lineLo g*(46/100-g) :=
      mul_nonneg (mul_nonneg hp.le hcl.le) (by linarith)
    linarith only [mul_le_mul h₄ hl (by norm_num) (h₅.trans h₄)]
  have hχ : chiMax s ≤ 7/25*g := by
    have hh := Light.chi_bound hs
    rw [Light.Data.χ, show (Light.input s).small = false by simp [Light.input,show s ≠ 3 by omega]] at hh
    exact hh
  have h₁ := Bernstein.var_quarter g hp.le hg
  have h₂ := Bernstein.var_one g hp.le hg
  have h₃ := mul_le_mul_of_nonneg_left hχ (show 0 ≤ 1-g^2 by nlinarith)
  rw [Data.vL,data_big he]
  simp only [Bool.false_eq_true,ite_false,lowerTest,data_g]
  unfold g C at *
  constructor <;> linarith only [h₁,h₂,h₃,h₀,hc]

theorem v_lower (hs : 3 ≤ s) (hu : Upper s) (h : HeavyCase s b) (k : b.Peak) :
    (input s).vL ≤ b.v := by
  have hm := h.mass
  have hu' := marked_lt_one hs hu hm
  have hg := (probs hs).1
  have h₁ : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hd : 0 < 1-p s^2 := by nlinarith
  have hpos := sub_nonneg.mpr (by linarith : p s ≤ 1)
  have hcost : lowerTest s b.m b.ell ≤ (1-p s^2)*b.v := by
    have h₂ := k.lower_score hs hu
    have h₃ := (k.bounds hs).2.2.2
    have he : (1-p s^2)*odds s*k.η ≤ (1-p s)*b.m := by
      linarith only [mul_le_mul_of_nonneg_left h₃ hpos]
    dsimp only [lowerTest]
    dsimp only [scoreCeiling] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_left he (mul_nonneg hd.le (b.peak_limit hs).2),
      mul_nonneg hg.le (sq_nonneg (rho s*b.ell))]
  obtain ⟨hl,hr⟩ := at_ends hs hu h k
  apply (mul_le_mul_iff_right₀ hd).mp
  apply le_trans _ hcost
  have hx := mul_nonneg (mul_nonneg hd.le hpos)
    (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hu'.le))
  unfold lowerTest at hl hr ⊢
  linarith only [hx,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu'.le),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hm)]

end
end FixT.Heavy
