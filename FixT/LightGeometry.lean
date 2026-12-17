module

public import FixT.LightScale

/-! Transfer of the scaled sign checks to the two level sets. -/

@[expose] public section
namespace FixT.Light.Data
noncomputable section
open Quartic

variable {W : Data}

def disc (B R F w T : ℝ) := B^2 - w*R - 4*T*F

theorem Good.l_pos (h : W.Good) : 0 < W.l := by rw [l]; linarith [h.g_pos]
theorem Good.O_nonneg (h : W.Good) : 0 ≤ W.O := by rw [O,l]; linarith [h.g_le]
theorem Good.delta_pos (h : W.Good) : 0 < W.δ := by rw [δ]; linarith [h.g_pos]
theorem Good.omega_nonneg (h : W.Good) : 0 ≤ W.O/W.l := div_nonneg h.O_nonneg h.l_pos.le

def omegaSq (W : Data) := 1-W.g^2 + W.O/W.l

theorem Good.omega_eq (h : W.Good) : W.ω = W.l*W.omegaSq := by
  rw [omegaSq,mul_add,mul_div_cancel₀ _ h.l_pos.ne',ω,O]
  ring

theorem Good.omega_pos (h : W.Good) : 0 < W.omegaSq := by
  have hω := h.geom.2.2.1
  rw [h.omega_eq] at hω
  exact pos_of_mul_pos_right hω h.l_pos.le

theorem Good.low_rad (h : W.Good) : 0 < W.params.R₀ := by
  have hh := h.geom.2.2.2.1
  rw [← W.low_radius h.l_pos] at hh
  exact pos_of_mul_pos_right hh h.l_pos.le

theorem Good.loss_id (h : W.Good) :
    W.denom = W.l*lossDenom W.params.R₁ W.params.δ W.params.z₀ := by
  change W.R₁-3*W.δ*W.Z*W.l = W.l*(W.params.R₁-3*W.δ*W.Z)
  rw [← W.high_radius h.l_pos]
  ring

theorem Good.loss_pos (h : W.Good) :
    0 < lossDenom W.params.R₁ W.params.δ W.params.z₀ := by
  have hh := h.geom.2.2.2.2.1
  rw [h.loss_id] at hh
  exact pos_of_mul_pos_right hh h.l_pos.le

theorem Good.high_rad (h : W.Good) : 0 < W.params.R₁ := by
  have hh := h.loss_pos
  change 0 < W.params.R₁-3*W.δ*W.Z at hh
  have hp : 0 < W.Z := by
    have hg := h.g_pos
    have hu : 0 < W.u := by unfold u; linarith [h.g_le]
    unfold Z A H
    positivity
  linarith [mul_pos h.delta_pos hp]

def coreB₁ (W : Data) := W.params.l₁-W.Q*W.β
def coreB₀ (W : Data) := W.params.l₀-W.Q*W.β

theorem B₀_eq (h : W.Good) : W.B₀ = W.l*W.coreB₀ := by
  change W.O*W.A+W.l*W.b₀ = W.l*(W.params.l₀-W.Q*W.β)
  have he : W.params.l₀ = W.lam*(W.C+4/5*W.u)/2+W.O/W.l*W.A := rfl
  rw [he,b₀]
  have := h.l_pos
  field_simp
  ring

theorem B₁_eq (h : W.Good) : W.B₁ = W.l*W.coreB₁ := by
  have he : W.params.l₁ = W.lam*(W.C+1)/2+W.O/W.l*W.A := rfl
  rw [B₁,coreB₁,he,b₁,R]
  have := h.l_pos
  field_simp
  ring

theorem disc₁_eq (h : W.Good) :
    W.disc₁ = W.l*disc W.coreB₁ W.params.R₁ (W.params.a₁-W.g*W.k) W.omegaSq W.T := by
  have hr : W.params.R₁ = W.v₁ + W.O/W.l*W.A^2 := by
    apply (mul_left_cancel₀ h.l_pos.ne')
    rw [W.high_radius h.l_pos,R₁,mul_add,← mul_assoc W.l (W.O/W.l),mul_div_cancel₀ _ h.l_pos.ne']
    ring
  have hb : W.coreB₁ = W.b₁+W.O/W.l*W.A := by
    change W.lam*(W.C+1)/2+W.O/W.l*W.A-W.Q*W.β = _
    unfold b₁ R; ring
  have hf : W.F₁ = W.l*(W.params.a₁-W.g*W.k) := by
    change W.F₁ = W.l*(W.α+W.Z+W.H*(W.C+1)+W.O/W.l*(W.Z+W.H)-W.g*W.k)
    have := h.l_pos
    unfold F₁ R; field_simp; ring
  rw [disc₁,disc,hb,hr,omegaSq,hf,← W.reduced_eq h.l_pos]
  ring

theorem disc₀_eq (h : W.Good) :
    W.disc₀ = W.l*disc W.coreB₀ W.params.R₀ W.F₀ W.omegaSq W.T := by
  have hr : W.params.R₀ = W.v₀ + W.O/W.l*W.A^2 := by
    apply (mul_left_cancel₀ h.l_pos.ne')
    rw [W.low_radius h.l_pos,R₀,mul_add,← mul_assoc W.l (W.O/W.l),mul_div_cancel₀ _ h.l_pos.ne']
    ring
  have hb : W.coreB₀ = W.b₀+W.O/W.l*W.A := by
    change W.lam*(W.C+4/5*W.u)/2+W.O/W.l*W.A-W.Q*W.β = _
    unfold b₀; ring
  rw [disc₀,disc,hb,hr,omegaSq,← W.reduced_eq h.l_pos]
  ring

end
end FixT.Light.Data
