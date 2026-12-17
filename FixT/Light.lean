module

public import FixT.PositiveRate
public import FixT.TruncManyData

/-! Denominator-free data for the small negative weight comparison.
The scale l = 3g removes the pole of Ω at zero. -/

@[expose] public section
namespace FixT.Light
noncomputable section

structure Data where
  g : ℝ
  b : ℝ
  c : ℝ
  C : ℝ
  r : ℝ
  small : Bool

def input (s : ℕ) : Data := ⟨p s,baseMass s,1-x s,odds s,rho s/p s,decide (s = 3)⟩

namespace Data
variable (W : Data)

def Q := 1+W.g
def u := 1-W.g
def R := 1+W.C
def H := W.g*W.u/2
def A := 1+W.H
def Z := W.A/10
def l := 3*W.g
def O := 1-W.l
def α := 7/16 + W.g*W.u
def β := -(13/50)+3/10*W.g+4/5*W.g^2
def δ := 29/200*(1+2*W.g)
def lam := 143/200+441/200*W.g+357/200*W.g^2
def slope := 211/1000 + 69/50*W.g
def j := 1/10+W.slope*W.g
def φ := (W.u/2-W.A*W.slope)/3
def κ := 3*W.δ^2
def t := W.l/2
def D := 3-27/10*W.g
def k := W.β*W.j+W.δ*W.j^2
def v₁ := 2*W.δ*(W.α+W.Z+W.g*W.R+W.k)+W.κ*W.R
def v₀ := 2*W.δ*(W.α+W.g*W.C)+W.κ*W.C
def R₁ := W.O*W.A^2+W.l*W.v₁
def R₀ := W.O*W.A^2+W.l*W.v₀
def ω := 1-W.l*W.g^2
def h := W.lam*W.Z-2*W.c*((W.α+W.Z+W.k)*W.β+W.v₁*W.j-W.O*W.A*W.φ)
def K := W.k^2+W.v₁*W.j^2-W.Z*(2*W.α+W.Z+2*W.H*W.R)-W.O*W.φ*(W.A*W.j+W.Z+W.H)
def h₀ := W.α*W.β+W.C*W.h/2+W.κ*W.t
def J := W.α+W.Z+W.H*W.R+W.k-W.lam*W.R*W.j/2+W.O*W.φ
def T := W.Q*W.δ
def reduced (y u v : ℝ) := W.l*y^2+W.O*(2*W.A*y-u*W.A^2)-(W.O+W.l*u)*v
def b₁ := W.lam*W.R/2-W.Q*W.β
def b₀ := W.lam*(W.C+4/5*W.u)/2-W.Q*W.β
def bS := W.lam*W.R/2-3/2*(W.β+2*W.δ*W.j)
def B₁ := W.O*W.A+W.l*W.b₁
def B₀ := W.O*W.A+W.l*W.b₀
def F₁ := W.l*(W.α+W.Z+W.H*W.R-W.g*W.k)+W.O*(W.Z+W.H)
def F₀ := W.α+W.H*W.C
def disc₁ := W.reduced W.b₁ (1-W.g^2) W.v₁-4*W.T*W.F₁
def disc₀ := W.reduced W.b₀ (1-W.g^2) W.v₀-4*W.T*W.l*W.F₀
def denom := W.R₁-3*W.δ*W.Z*W.l
def loss := W.reduced W.bS (3/4) (W.v₁-3*W.δ*W.Z)

def geometry : Prop :=
  0 < 16*W.T*W.ω*((W.F₀*W.R₀+W.B₀*W.h₀)*W.R₀+W.T*W.l^2*W.h₀^2)-W.R₀*W.disc₀^2 ∧
  0 < 16*W.T*W.ω*W.R₁*W.J-W.disc₁^2 ∧
  0 < W.ω ∧ 0 < W.R₀ ∧ 0 < W.denom ∧ 0 < W.J ∧
  0 < W.B₁-2*W.T*W.l*W.j ∧ 0 < W.B₀*W.R₀+2*W.T*W.l^2*W.h₀ ∧ 0 < W.denom*W.D-W.loss

def ρ := W.g*W.r
def ε := W.g*W.ρ
def x := 1-W.b
def V := if W.small then W.C-(W.C-1)*W.ε else W.C
def ah : ℝ := if W.small then 31/50 else 4/5
def χ := if W.small then 5/48 else 7/25*W.g
def b₂ := 1-4*W.g+W.g^2
def d := 1-W.g^2
def ξ := 1-2*W.g/3
def ζ := 7/50+W.g/2
def L := 2*W.δ*W.u*(W.Q+W.β) + W.δ^2*(if W.small then 7/5*W.b₂ else W.b₂)
def kP := if W.small then -W.δ^2*(49/100)*W.b₂ else (0:ℝ)
def N := 2*W.δ*W.u*(W.Q+W.β) - W.δ^2*(if W.small then W.b₂/2 else W.b₂/4)
def kN := if W.small then -W.δ^2*W.b₂/16 else (0:ℝ)
def cut := if W.small then min W.lam (W.L/W.ζ) else W.lam
def price (a : ℝ) := W.kP+W.L*(1-W.ε*(1-a))-W.ξ*W.cut/10
def probe := W.b*W.C+W.g*W.x
def bx := W.g*W.x

def prices : Prop :=
  let p₀ := W.price (1/10)
  0 < W.L ∧ 0 < W.N ∧
  0 < p₀-W.kN-W.lam*W.d*W.χ ∧
  0 < (p₀+W.N/4-W.kN)*W.probe^2*W.Q - W.lam*W.d*
    ((W.probe-W.bx)*W.probe*(W.Q*W.d/4+W.g^2*W.C)+W.Q*W.g*W.bx*(W.probe-W.Q*W.bx/4)/4)

def E := W.ρ^2-W.g*W.u*W.ε*W.ρ-W.g^3*W.ε^2
def constant (a : ℝ) :=
  W.b*W.α^2+W.x*W.K+W.g^3*W.V-(2*W.α+2*W.H*W.C)*W.ρ+W.E*(1-a) +
    W.J*W.g*W.Q/6+W.D*(W.g*W.Q)^2/(400*a) +
    W.O*W.g*W.r^2*(1-W.H*W.g)^2*(1-a)/3+W.O*W.g*W.Q^2*W.V/12
def coefficient (a : ℝ) :=
  1+2*W.H-W.g^3+2*W.β-W.lam*W.C+W.h+W.β^2+2*W.δ*(W.α+W.g*W.C-W.d*W.ρ*(1-a))+
    W.price a+W.κ*(W.R-2*a*W.t)-W.O*W.g*W.Q^2/12
def score (a w : ℝ) :=
  W.constant a + W.coefficient a*w + W.κ*(a*W.t^2+4*W.g*W.ε*(W.g-(1-a)*w-a*W.t))
def corner (a w : ℝ) := -(W.score a w)*W.R₀-W.l*W.h₀^2*a/(1-a)
def corners : Prop :=
  0 < W.corner (1/10) 0 ∧ 0 < W.corner (1/10) W.V ∧ 0 < W.corner W.ah 0 ∧ 0 < W.corner W.ah W.V

end Data
end
end FixT.Light
