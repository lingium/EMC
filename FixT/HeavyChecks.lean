module

public import FixT.Heavy

/-! Scalar conditions for the heavy-coordinate estimates. -/

@[expose] public section
namespace FixT.Heavy.Data
noncomputable section
variable (W : Data)

structure Checked : Prop where
  L : 0 < W.L
  N : 0 < W.N
  delta : 0 < W.δ
  lam : 0 < W.lam
  r : 1 ≤ W.r
  sM : 0 < W.sM
  eta : 0 < W.eta
  cut : 0 < W.cut
  small : W.small = true → W.sM ≤ W.lam*W.u*W.g
  sup : W.lam*(W.g*(W.ξ-W.A*W.aL)-W.Δ*W.C*W.Q) ≤ W.sM*W.Q
  posA : ∀ a, W.aL ≤ a → a ≤ W.aH → W.kP+W.sM+W.L*W.Z a ≤ W.price a
  posB : ∀ a, W.aL ≤ a → a ≤ W.aH → W.kP+W.L*W.cut+W.sM*W.Z a/W.cut ≤ W.price a
  posC : ∀ a, W.aL ≤ a → a ≤ W.aH → 0 ≤ W.posGap a W.cut
  posD : ∀ a, W.aL ≤ a → a ≤ W.aH → 0 ≤ W.posGap a (W.U a-W.aL)
  room_mono : Monotone W.room
  slope : W.Dp/5 ≤ W.N
  cj : 0 < W.CJ 1
  neg₀ : W.I 4 ≤ W.room 0
  neg₁ : W.C*W.I 4-W.CJ 4/5 ≤ W.C*W.room 0
  neg₂ : W.C*W.I 1-W.CJ 1/5 ≤ W.C*W.room 0
  neg₃ : (W.I 1+W.Dp*W.C*W.eta-W.room W.aHat)^2 ≤ 4*W.CJ 1*W.Np*W.eta

end
end FixT.Heavy.Data
