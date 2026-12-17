module

public import FixT.LightCase

/-! The data for the single parameter choice in the heavy case.
The fields m and η are reserved for the actual marked coordinate. -/

@[expose] public section
namespace FixT.Heavy
noncomputable section

structure Data where
  g : ℝ
  b : ℝ
  c : ℝ
  C : ℝ
  ρ : ℝ
  small : Bool

def input (s : ℕ) : Data := ⟨p s,baseMass s,1-x s,odds s,rho s,decide (s=3)⟩

namespace Data
variable (W : Data)

def Q := 1+W.g
def u := 1-W.g
def R := 1+W.C
def d := 1-W.g^2
def ρ₀ := W.d*W.ρ
def eps := W.g*W.ρ
def x := 1-W.b
def H := W.g*W.u/2
def A := 1+W.H
def α := if W.small then 1033/1000 else 103/100-1/5*W.g
def β := if W.small then 67/250 else 13/50-21/50*W.g
def δ := if W.small then 293/1000 else 18/125*W.Q
def j := if W.small then 68/125 else 9/50+9/5*W.g
def r : ℝ := if W.small then 1027/1000 else 4/3
def sM : ℝ := if W.small then 8/25 else 1/4
def lam := if W.small then 47/20 else 10/7+59/50*W.g-29/25*W.g^2
def aL := W.g/4
def aH : ℝ := if W.small then 31/50 else 1/2
def eta : ℝ := if W.small then 8/25 else 3/10
def aHat := if W.small then 46/125 else 3/10+43/100*W.g^2
def vL := if W.small then 3/10 else 9/25-W.g/10
def V := if W.small then W.C-(W.C-1)*W.eps else W.C
def wH := if W.small then W.V-1/24 else W.C
def cut : ℝ := if W.small then 14/25 else 1/2
def p0 := if W.small then 53/125 else 77/200-141/500*W.g
def p1 := if W.small then 273/500 else 27/100+89/100*W.g-143/50*W.g^2
def dp := if W.small then (W.p1-W.p0)/(W.aH-W.aL) else 2*(W.p1-W.p0)
def pbase := if W.small then W.p0-W.dp*W.aL else W.p0
def price (a : ℝ) := W.pbase+W.dp*a
def U (a : ℝ) := 1-W.eps*(1-a)
def b₂ := 1-4*W.g+W.g^2
def L := 2*W.δ*W.u*(W.Q+W.β)+W.δ^2*(if W.small then 7/5*W.b₂ else W.b₂)
def N := 2*W.δ*W.u*W.r^2*(W.Q+W.r*W.β)-W.δ^2*W.r^4*(if W.small then 3/5*W.b₂ else W.b₂)
def kP := if W.small then -(49/100)*W.δ^2*W.b₂ else 0
def kN := if W.small then -(9/100)*W.δ^2*W.r^4*W.b₂ else 0
def ξ := 1-W.g/2
def Δ := W.g*W.Q/8
def φ := W.ξ-W.A*W.aL
def k := W.β*W.j+W.δ*W.j^2
def R₀ := 2*W.δ*(W.α+W.g*W.C)
def R₁ := 2*W.δ*(W.α+1/4+W.g*W.R+W.k)
def h := W.lam*(1/4)-2*W.c*((W.α+1/4+W.k)*W.β+W.R₁*W.j)
def h₀ := W.α*W.β+W.C*W.h/2-W.sM/2
def K := W.k^2+W.R₁*W.j^2-1/4*(2*W.α+1/4+2*W.H*W.R)
def J := W.α+1/4+W.H*W.R+W.k-W.lam*W.R/2*W.j
def A₁ := 2*W.β-W.lam*W.C+W.h
def A₂ (a : ℝ) := W.β^2+2*W.δ*(W.α+W.g*W.C-W.ρ₀*(1-a))
def offset (a : ℝ) :=
  (W.r-1)*W.A₁+(W.r^2-1)*W.A₂ a+3*W.δ^2*(W.r^4-1)*W.wH*(1-a)
def room (a : ℝ) := W.price a-W.offset a-W.kN
def Bp := W.lam*W.r*W.d
def Dp := W.Bp*W.d
def Np := W.N+W.lam*W.r*W.u*W.g^3/4
def I (r : ℝ) := W.sM*W.r+W.Bp*W.g/(4*r)
def CJ (r : ℝ) := W.sM*W.r*W.R+W.Bp*W.g*W.C*(1-W.C*(1-r)^2)/(4*r)-W.lam*W.r*W.u*W.g^2*W.C^2
def Z (a : ℝ) := if W.small then min (a-W.aL) (W.g/W.Q^2)
  else (W.sM+W.lam*W.u*W.g)^2/(4*W.sM*W.lam*W.u*W.Q^2)
def posGap (a w : ℝ) :=
  let d := W.U a-w
  W.Q*(w*(W.price a-W.kP-W.L*w)-W.sM*(a-W.aL)) +
    W.lam*((W.ξ-W.A*d)*(W.Q*a-W.g*W.aL)-W.Δ*W.Q*(d*W.R-W.C*W.aL))

def params : Quartic.Params :=
  ⟨W.g,W.C,W.α,W.β,W.δ,W.j,0,W.lam,1/4,W.sM,1,0⟩

end Data
end
end FixT.Heavy
