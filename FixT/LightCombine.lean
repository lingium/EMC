module

public import FixT.LightShift

/-! Cancellation of the quadratic variance term. The difference between
the corner test and the exact finite limit is a sum of nonnegative terms. -/

@[expose] public section
namespace FixT.Light.Data
noncomputable section

variable (W : Data)

def total (a w n R : ℝ) :=
  let l := 1-a
  let v := w*l
  W.params.core 1 (W.b*l) (W.x*l) a v n (W.ε*l) (R*l) +
    W.price a*(v-n)+W.price a*n +
    W.κ*((1+W.C)*v+W.t^2*a-(v+a*W.t)^2-W.ε*l*(v+a*W.t)^2) +
    (W.J*W.g*W.Q/6 + W.D*(W.g*W.Q)^2/(400*a))*l

def surplus (a w R : ℝ) :=
  let l := 1-a
  (W.g^3+W.O*W.g*W.Q^2/12)*(W.V-R)*l +
    W.O*W.g^3*W.Q^2/12*W.ρ^2*l^2 +
    W.κ*W.ε*l*(w*l+a*W.t-2*W.g)^2

set_option maxHeartbeats 2400000 in
theorem cancellation (h : W.Good) (a w n R : ℝ) :
    W.total a w n R + W.surplus a w R = (1-a)*W.score a w + W.params.M*a := by
  have hl := h.l_pos
  have hg := h.g_pos
  unfold total
  simp only [Quartic.Params.core, W.K_eq hl,W.h_eq hl h.inv,one_pow,sub_self,zero_mul,add_zero]
  simp only [show W.params.g = W.g from rfl,show W.params.H = W.H from rfl,
    show W.params.C = W.C from rfl,show W.params.Ω = W.O/W.l from rfl,
    show W.params.A = W.A from rfl,show W.params.δ = W.δ from rfl,
    show W.params.lambda = W.lam from rfl,show W.params.α = W.α from rfl,
    show W.params.β = W.β from rfl]
  have he : W.O/W.l = W.O*W.g⁻¹/3 := by rw [l];ring
  have h₁ : -(W.ε*(1-a))/W.g = -W.ρ*(1-a) := by unfold ε;field_simp
  have h₂ : W.g⁻¹^2*(W.ε*(1-a))^2 = W.ρ^2*(1-a)^2 := by unfold ε;field_simp
  have h₃ : (W.g⁻¹^2-(1-W.g)-W.g^3)*(W.ε*(1-a))^2 = W.E*(1-a)^2 := by
    unfold E ε u at *
    linarith only [h₂]
  rw [h₁,h₃,he]
  unfold score constant coefficient surplus
  dsimp only [E,ε,ρ,u,A,H,Q,d,κ,Data.R]
  field_simp
  ring

end
end FixT.Light.Data
