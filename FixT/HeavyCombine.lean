module

public import FixT.HeavyCorners

/-! Cancel the decreasing-coordinate correction and compare with the
variance endpoints in B.6. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT.Heavy
noncomputable section

namespace Data
variable (W : Data)

def combined (a v n V : ℝ) :=
  W.params.core W.r (W.b*(1-a)) (W.x*(1-a)) a v n (W.eps*(1-a)) (V*(1-a)) +
    W.price a*(v-n) + (W.price a-W.offset a)*n

def difference (a v n V : ℝ) :=
  (W.V-V)*(1-a)*W.g^3 + 3*W.δ^2*(W.r^2-1)*n*
    ((W.r^2+1)*(W.wH*(1-a)-v)+(W.r^2-1)*(v-n))

set_option maxHeartbeats 1200000 in
theorem identify (h : W.Good) (a v n V : ℝ) :
    W.combined a v n V + W.difference a v n V =
      W.principal a v + W.params.M*a := by
  have hg := h.hg
  have h₁ : -(W.eps*(1-a))/W.g = -W.ρ*(1-a) := by unfold eps;field_simp
  have h₂ : (W.g⁻¹^2-(1-W.g)-W.g^3)*(W.eps*(1-a))^2 = W.E₁*(1-a)^2 := by
    unfold E₁ H eps u
    field_simp
  unfold combined Quartic.Params.core
  simp only [K_eq W,h_eq h,show W.params.Ω = 0 from rfl,show W.params.g = W.g from rfl,
    show W.params.α = W.α from rfl,show W.params.β = W.β from rfl,
    show W.params.δ = W.δ from rfl,show W.params.C = W.C from rfl,
    show W.params.lambda = W.lam from rfl,zero_mul,add_zero,one_mul,h₁,h₂]
  have h₃ : 2*W.δ*(1-W.g^2)*(W.eps*(1-a))*((v+(W.r^2-1)*n)/W.g) =
      2*W.δ*W.ρ₀*(1-a)*(v+(W.r^2-1)*n) := by
    unfold ρ₀ d eps;field_simp
  rw [h₃]
  unfold difference principal coef offset A₁ A₂ E₀ H u
  ring

theorem Good.comparison {W : Data} (h : W.Good) {a v n V : ℝ} (ha : a < 1) (hn : 0 ≤ n)
    (hnv : n ≤ v) (hv : v ≤ W.wH*(1-a)) (hV : V ≤ W.V) :
    W.combined a v n V ≤ W.principal a v + W.params.M*a := by
  rw [← W.identify h]
  apply le_add_of_nonneg_right
  have h₁ := sub_nonneg.mpr hV
  have h₂ := sub_nonneg.mpr hv
  have h₃ := sub_nonneg.mpr hnv
  have h₄ := sub_pos.mpr ha
  have hr : 0 ≤ W.r^2-1 := sub_nonneg.mpr (one_le_pow₀ h.chk.r)
  have hg := h.hg
  unfold difference
  positivity

end Data

variable {s : ℕ} {b : Chain s}

theorem upper_V (hs : 3 ≤ s) : secondParam s ≤ (input s).V := by
  rw [Data.V]
  split
  · exact (C_param hs).1.le
  exact second_le hs

theorem combine (hs : 3 ≤ s) (hu : Upper s) (h : HeavyCase s b) (k : b.Peak)
    (hloss : let W := input s
      AtMost (fun n => bern (p (s+1)) (b.V n) (W.params.extra (b.T n) s (b.V n)))
        (W.G*(W.floorCost b.a/W.Q))) : False := by
  let W := input s
  have ho : W.Good := good hs
  obtain ⟨ha,ha',_⟩ := peak_bounds hs hu h k
  have hvl := v_lower hs hu h k
  have hv := v_upper hs hu h k
  have hlocal := local_limit b hs hu ho.chk h.merged h.mass ha ha' (fun f => all_eta hs hu h f)
  have hbound := W.params.plain_limit hs hu ho.valid rfl rfl hlocal (atMost_zero fun _ => by
    simp [Quartic.Params.shift,Quartic.Params.adjustment,Data.params]) hloss
  rw [add_zero] at hbound
  have he : W.params.atLimit b W.r + W.price b.a*(b.v-b.negEnergy) +
      (W.price b.a-W.offset b.a)*b.negEnergy = W.combined b.a b.v b.negEnergy (secondParam s) := by
    unfold Quartic.Params.atLimit Data.combined
    rw [← data_x s]
    rfl
  rw [he] at hbound
  obtain ⟨hn,hnv⟩ := b.negative_limit_bound hs
  exact (ho.negative ha ha' hvl hv).not_ge
    (hbound.trans (add_le_add (ho.comparison b.mass hn hnv hv (upper_V hs)) le_rfl))

end
end FixT.Heavy
