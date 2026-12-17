module

public import FixT.HeavyVerified

/-! Unscale the heavy-case geometric conditions. -/

@[expose] public section
namespace FixT.Heavy
noncomputable section
open Quartic

structure Data.Good (W : Data) : Prop where
  chk : W.Checked
  geom : W.geometry
  corners : W.corners
  hg : 0 < W.g
  hu : W.g ≤ 1/3
  hc : 0 < W.C
  inv : W.c = 1/(1+W.C)
  hr : 0 < W.ρ
  wh : 0 < W.wH

theorem good {s : ℕ} (hs : 3 ≤ s) : Data.Good (input s) := by
  obtain ⟨h,_,_,h'⟩ := tests hs
  have hg := (probs hs).1
  refine ⟨checked hs,h,h',hg,one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hs),odds_pos hs,(Light.good hs).inv,rho_pos hs,?_⟩
  rcases hs.eq_or_lt with he | he
  · subst s;norm_num [input,Data.wH,Data.V,Data.eps,rho,odds,baseMass,x,p,q]
  simpa [Data.wH,input,show s ≠ 3 by omega] using odds_pos hs

namespace Data
variable {W : Data}

theorem Good.hr₀ (h : Good W) : 0 < W.R₀ := by
  have ha : 0 < W.α := by unfold α;split <;> linarith [h.hu]
  exact mul_pos (mul_pos (by norm_num) h.chk.delta) (add_pos ha (mul_pos h.hg h.hc))

theorem Good.hr₁ (h : Good W) : 0 < W.R₁ := by
  have hh := h.geom.2.2.1
  unfold Rt at hh
  linarith [h.chk.delta]

theorem R₀_eq (W : Data) : W.params.R₀ = W.R₀ := by simp [params,Params.R₀,R₀]
theorem R₁_eq (W : Data) : W.params.R₁ = W.R₁ := by simp [params,Params.R₁,R₁,R,k,f,Params.k]
theorem h_eq (h : Good W) : W.params.h = W.h := by
  rw [Params.h,W.R₁_eq,Data.h,h.inv]
  change W.lam*(1/4)-2/(1+W.C)*((W.α+1/4+W.k)*W.β-0*W.A*(1/4+W.H)+W.R₁*W.j) = _
  ring

theorem Good.m_eq (h : Good W) : W.params.m = W.h₀ := by
  rw [Params.m,h_eq h]; rfl

theorem K_eq (W : Data) : W.params.K = W.K := by
  rw [Params.K,W.R₁_eq]
  change W.k^2+W.R₁*W.j^2-1/4*(2*W.α+1/4+W.g*W.u*(1+W.C))-0*(1/4+W.H)^2 = _
  unfold K H R; ring

theorem a₁_eq (W : Data) : W.params.a₁ = W.α+1/4+W.H*W.R := by
  change W.α+1/4+W.H*(W.C+1)+0*(1/4+W.H) = _
  unfold R;ring
theorem l₁_eq (W : Data) : W.params.l₁ = W.L₁ := by
  change W.lam*(W.C+1)/2+0*W.A = _
  unfold L₁ R;ring

theorem J_eq (W : Data) :
    lossValue W.params.a₁ W.params.l₁ W.params.β W.params.δ W.params.j = W.J := by
  rw [lossValue,W.a₁_eq,W.l₁_eq];rfl

theorem Good.valid (h : Good W) : W.params.Valid := by
  obtain ⟨h₁,h₀,hr,_,_,hh₁,hh₀⟩ := h.geom
  refine ⟨add_pos zero_lt_one h.hc,le_rfl,⟨3/5,16/25,?_⟩,⟨3/5,16/25,?_⟩,?_⟩
  · rw [Params.lowGeometry,W.R₀_eq,h.m_eq]
    have hl : W.params.l₀ = W.lam*(W.C+W.u)/2 := by simp [params,Params.l₀,u]
    rw [hl]
    refine ⟨by norm_num,h.hr₀,h.chk.delta,by norm_num,by change _ ≤ 1+(0:ℝ); norm_num,?_,?_⟩
    · change 0 ≤ W.lam*(W.C+W.u)/2-(1+3/5)*W.β-2*((1+3/5)*W.δ)*(-W.h₀/W.R₀)
      have := h.hr₀
      unfold B₀ T at h₀
      field_simp; linarith only [h₀]
    · rw [mul_zero,sub_zero,show (1:ℝ)+3/5 = 8/5 by norm_num]
      change W.D₀^2 ≤ 16*W.T*(16/25)*W.R₀*
        (W.F₀-W.B₀*(-W.h₀/W.R₀)+W.T*(-W.h₀/W.R₀)^2)
      have hp := h.hr₀
      have he : W.R₀ = 2*W.δ*(W.α+W.g*W.C) := rfl
      have hhs : 0 < 16*W.T*(16/25)*((W.F₀*W.R₀+W.B₀*W.h₀)*W.R₀+W.T*W.h₀^2)-
          W.R₀*W.D₀^2 := by
        have ha := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) h.chk.delta) hh₀
        unfold T at ha ⊢
        rw [he] at ha ⊢
        linarith only [ha]
      field_simp
      linarith only [hhs]
  · rw [Params.highGeometry,W.R₁_eq,W.a₁_eq,W.l₁_eq]
    refine ⟨by norm_num,h.hr₁,h.chk.delta,by norm_num,by change _ ≤ 1+(0:ℝ);norm_num,?_,?_⟩
    · rw [show (1:ℝ)+3/5 = 8/5 by norm_num]
      exact h₁.le
    · rw [show (1:ℝ)+3/5 = 8/5 by norm_num]
      change W.D₁^2 ≤ 16*W.T*(16/25)*W.R₁*(W.F₁-W.B₁*W.j+W.T*W.j^2)
      rw [show W.F₁-W.B₁*W.j+W.T*W.j^2 = W.J by unfold F₁ B₁ T J L₁ k;ring]
      linarith only [hh₁]
  · rw [lossDenom,W.R₁_eq];exact hr

theorem Good.G_pos (h : Good W) : 0 < W.G := by
  obtain ⟨_,_,hr,hs,hj,_⟩ := h.geom
  unfold G Fk
  positivity

end Data
end
end FixT.Heavy
