module

public import FixT.HeavyChecks

/-! Sign tests after clearing the positive denominators in Appendix B.6. -/

@[expose] public section
namespace FixT.Heavy.Data
noncomputable section
variable (W : Data)

def T := 8/5*W.δ
def L₁ := W.lam*W.R/2
def F₁ := W.α+1/4+W.H*W.R-3/5*W.k
def F₀ := W.α+W.H*W.C
def B₁ := W.L₁-8/5*W.β
def B₀ := W.lam*(W.C+W.u)/2-8/5*W.β
def D₁ := W.B₁^2-16/25*W.R₁-4*W.T*W.F₁
def D₀ := W.B₀^2-16/25*W.R₀-4*W.T*W.F₀
def Rt := W.R₁-3*W.δ*(1/4)
def St := (W.L₁-3/2*(W.β+2*W.δ*W.j))^2-3/4*W.Rt
def Fk := 2*W.J*W.Rt+W.St*(1/4)
def G := W.Fk/W.Rt

def geometry : Prop :=
  0 < W.B₁-2*W.T*W.j ∧ 0 < W.B₀*W.R₀+2*W.T*W.h₀ ∧
  0 < W.Rt ∧ 0 < W.St ∧ 0 < W.J ∧
  0 < 16*W.T*(16/25)*W.R₁*W.J-W.D₁^2 ∧
  0 < 16*W.T*(16/25)*((W.F₀*W.R₀+W.B₀*W.h₀)*(W.α+W.g*W.C)+(8/5)*W.h₀^2/2)-
    (W.α+W.g*W.C)*W.D₀^2

def rs := W.dp+3*W.δ^2*(W.r^4-1)*W.wH-(W.r^2-1)*2*W.δ*W.ρ₀

def negTests : Prop :=
  0 < W.CJ 1 ∧ 0 < W.rs ∧ 0 < W.room 0-W.I 4 ∧
  0 < W.C*(W.room 0-W.I 4)+W.CJ 4/5 ∧ 0 < W.N-W.Dp/5 ∧
  0 < W.C*(W.room 0-W.I 1)+W.CJ 1/5 ∧
  0 < 4*W.CJ 1*W.Np*W.eta-(W.I 1+W.Dp*W.C*W.eta-W.room W.aHat)^2

def lowGap (a : ℝ) :=
  let num := (W.sM+W.lam*W.u*W.g)^2
  let den := 4*W.lam*W.u*W.Q^2
  0 < (W.price a-W.sM)*W.sM*den-W.L*num ∧ 0 < (W.price a-W.L/2)*den-2*num

def endGap (a : ℝ) := W.posGap a (W.U a-W.aL)
def avg := (W.aL+W.aH)/2

def posTests : Prop :=
  0 < W.L ∧ 0 < W.N ∧
  0 < W.sM*W.Q-W.lam*(W.g*(W.ξ-W.A*W.aL)-W.Δ*W.C*W.Q) ∧
  0 < W.posGap W.aL W.cut ∧ 0 < W.posGap W.aH W.cut ∧
  0 < W.endGap W.aL ∧ 0 < W.endGap W.aH ∧
  0 < 4*W.endGap W.avg-W.endGap W.aL-W.endGap W.aH

def charge (a : ℝ) :=
  if W.small then 83/2500-19/400*a else W.g*(51/500-39/500*W.g)

def floorCost (a : ℝ) := W.charge a * W.Q + W.g*(1/4)*W.x*(1-a)
def E₀ := W.b*W.α^2+W.x*W.K+W.g^3*W.V-(2*W.α+2*W.H*W.C)*W.ρ
def E₁ := W.ρ^2-2*W.H*W.eps*W.ρ-W.g^3*W.eps^2
def coef (a : ℝ) := 1+2*W.H-W.g^3+W.A₁+W.A₂ a+W.price a
def principal (a v : ℝ) := (1-a)*(W.E₀+W.E₁*(1-a))+(W.coef a+3*W.δ^2*v)*v
def extraCost (a : ℝ) := W.Q*W.h₀^2*a*W.Rt + W.Fk*W.R₀*W.floorCost a
def endTest (a v : ℝ) := -W.principal a v*W.Q*W.R₀*W.Rt-W.extraCost a

def corners : Prop :=
  0 < W.endTest W.aL W.vL ∧ 0 < W.endTest W.aL (W.wH*(1-W.aL)) ∧
  0 < W.endTest W.aH W.vL ∧ 0 < W.endTest W.aH (W.wH*(1-W.aH)) ∧
  0 < W.extraCost 1

end
end FixT.Heavy.Data
