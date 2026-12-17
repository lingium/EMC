module

public import FixT.LightGeometry

/-! The scaled tests imply the geometric hypotheses of the quartic. -/

@[expose] public section
namespace FixT.Light.Data
noncomputable section
open Quartic
variable {W : Data}

theorem Good.low (h : W.Good) : W.params.lowGeometry W.g W.omegaSq := by
  obtain ⟨hd,_,_,_,_,_,_,hl,_⟩ := h.geom
  rw [← W.low_radius h.l_pos, B₀_eq h,← W.m_eq h.l_pos h.inv] at hd hl
  rw [h.omega_eq,disc₀_eq h] at hd
  have hp := h.low_rad
  have hq := h.l_pos
  refine ⟨by linarith [h.g_pos],hp,h.delta_pos,h.omega_pos.le,?_,?_,?_⟩
  · change W.g^2+W.omegaSq ≤ 1+W.O/W.l
    unfold omegaSq; exact le_of_eq (by ring)
  · change 0 ≤ W.coreB₀-2*W.T*(-W.params.m/W.params.R₀)
    have ha : 0 ≤ W.coreB₀*W.params.R₀+2*W.T*W.params.m := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hq)).mp
      linarith only [hl]
    field_simp; linarith only [ha]
  · have he : 16*W.T*W.omegaSq*((W.F₀*W.params.R₀+W.coreB₀*W.params.m)*W.params.R₀+
        W.T*W.params.m^2) - W.params.R₀*(disc W.coreB₀ W.params.R₀ W.F₀ W.omegaSq W.T)^2 ≥ 0 := by
      apply (mul_le_mul_iff_right₀ (pow_pos hq 3)).mp
      linarith only [hd]
    rw [mul_zero,sub_zero]
    change (disc W.coreB₀ W.params.R₀ W.F₀ W.omegaSq W.T)^2 ≤
      16*W.T*W.omegaSq*W.params.R₀*(W.F₀-W.coreB₀*(-W.params.m/W.params.R₀)+
        W.T*(-W.params.m/W.params.R₀)^2)
    field_simp
    linarith only [he]

theorem Good.high (h : W.Good) : W.params.highGeometry W.g W.omegaSq := by
  obtain ⟨_,hd,_,_,_,_,hl,_⟩ := h.geom
  rw [B₁_eq h] at hl
  rw [h.omega_eq,disc₁_eq h,← W.high_radius h.l_pos] at hd
  refine ⟨by linarith [h.g_pos],h.high_rad,h.delta_pos,h.omega_pos.le,?_,?_,?_⟩
  · change W.g^2+W.omegaSq ≤ 1+W.O/W.l
    unfold omegaSq; exact le_of_eq (by ring)
  · change 0 ≤ W.coreB₁-2*W.T*W.j
    apply (mul_le_mul_iff_right₀ h.l_pos).mp
    linarith only [hl]
  · have he : W.params.a₁-W.g*W.k-W.coreB₁*W.j+W.T*W.j^2 = W.J := by
      rw [← W.J_eq h.l_pos]
      change W.params.a₁-W.g*W.k-W.coreB₁*W.j+W.T*W.j^2 =
        W.params.a₁+W.k-W.params.l₁*W.j
      unfold T k coreB₁ Q
      ring
    change (disc W.coreB₁ W.params.R₁ (W.params.a₁-W.g*W.k) W.omegaSq W.T)^2 ≤
      16*W.T*W.omegaSq*W.params.R₁*(W.params.a₁-W.g*W.k-W.coreB₁*W.j+W.T*W.j^2)
    rw [he]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos h.l_pos)).mp
    linarith only [hd]

theorem Good.valid (h : W.Good) : W.params.Valid :=
  ⟨add_pos zero_lt_one h.C_pos,h.omega_nonneg,⟨_,_,h.low⟩,⟨_,_,h.high⟩,h.loss_pos⟩

theorem Good.shortfall (h : W.Good) :
    max 0 (lossSlope W.params.β W.params.δ W.params.j W.params.l₁ ^ 2 /
      lossDenom W.params.R₁ W.params.δ W.params.z₀ - (3/4+W.params.Ω)) ≤ W.D := by
  have ht := h.geom.2.2.2.2.2.2.2.2
  have h₁ : lossSlope W.params.β W.params.δ W.params.j W.params.l₁ =
      W.bS+W.O/W.l*W.A := by
    change W.lam*(W.C+1)/2+W.O/W.l*W.A-3/2*(W.β+2*W.δ*W.j) = _
    unfold bS R; ring
  have h₂ : lossDenom W.params.R₁ W.params.δ W.params.z₀ =
      W.v₁-3*W.δ*W.Z+W.O/W.l*W.A^2 := by
    apply mul_left_cancel₀ h.l_pos.ne'
    rw [← h.loss_id,denom,R₁,mul_add,← mul_assoc W.l (W.O/W.l),mul_div_cancel₀ _ h.l_pos.ne']
    ring
  refine max_le (by unfold D;linarith [h.g_le]) ?_
  rw [h₁,sub_le_iff_le_add,div_le_iff₀ h.loss_pos]
  rw [h.loss_id,loss,← W.reduced_eq h.l_pos] at ht
  rw [h₂] at ht ⊢
  change _ ≤ (W.D + (3/4+W.O/W.l))*_
  apply (mul_le_mul_iff_right₀ h.l_pos).mp
  linarith only [ht]

end
end FixT.Light.Data
