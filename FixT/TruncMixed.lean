module

public import FixT.TruncReciprocal

/-! The large-parameter angular expression with all vanishing powers of g cancelled. -/

@[expose] public section
namespace FixT.Trunc.Many
noncomputable section

structure Mix where
  g : ℝ
  c : ℝ
  C : ℝ
  R : ℝ

def data (s : ℕ) : Mix := ⟨p s,1-x s,odds s,rho₁ s⟩

structure Quadratic where
  t : ℝ
  l : ℝ
  q : ℝ

def Quadratic.val (P : Quadratic) (x : ℝ) := P.t + P.l*x + P.q*x^2

namespace Mix
variable (P : Mix)

def ρ := P.g*P.R
def ε := P.g*P.ρ
def U := 1-9/10*P.ε
def V := P.C+(1-P.C)*P.ε
def u := 1-P.g
def Q := 1+P.g
def ui := P.U⁻¹
def bi := (1+P.C)*(1-P.ε)⁻¹
def bu := (1+P.C)*P.ui
def f := (1+121/100*P.g)⁻¹
def η := (1-121/100*P.g)*P.f
def ω := 11/5*P.f
def α := 2/5*P.ω
def l := (1-29/20*P.g)*(2/5)
def li := P.l⁻¹
def h := P.α*(1-11/10*P.l)
def di := (1+P.g*P.u/2-31/50*P.U)⁻¹
def ci := (1+P.C*P.g^2)⁻¹
def n := negMax P.g

def R₂ (a : ℝ) :=
  P.g*P.V+(P.R^2-P.u*P.R*P.ε-P.g*P.ε^2)*(1-a)-P.u*P.C*P.R
def m (r : ℝ) := (9/5-2*r)*(2/5)
def r' (a r : ℝ) := r-P.α*(31/50)*a
def B (a r : ℝ) := m r*P.η + P.r' a r*P.ω - P.u*(2/5)*P.bu/2
def a₁ (a r : ℝ) :=
  (r-m r*P.g*P.li)*2*P.α + P.g*(P.α*P.li)^2*(31/50)*a
def a₂ (a : ℝ) :=
  P.g^2*P.Q^2*(1-a)*P.ui*P.di/16+(1-P.c)*(31/50)*a^2
def bₐ (a : ℝ) := P.c*(1-P.ε*(1-a))
def X (a r : ℝ) :=
  P.r' a r^2 + m r^2*P.g - P.B a r*2*(2/5)*P.ρ*(1-a)*P.ui +
    ((P.B a r^2-m r^2)*P.g+r^2-P.r' a r^2)*P.bₐ a +
    P.a₁ a r*P.a₂ a + P.g*(4/25)*(1-a)*P.ui^2*P.R₂ a
def Y (a r : ℝ) :=
  ((P.B a r-m r)*P.l+r-P.r' a r)*2*P.c*P.U + 1 +
    4/25*(841/400*P.g+P.u-P.g*P.g)-2*P.h*(1-P.c)
def L (a : ℝ) := (1-P.g*P.g)*(P.g/4+(1-P.g*P.g)*P.C*a*P.ci)
def raw (y r a n : ℝ) := P.X a r + P.Y a r*y + 2*P.h*P.c*P.L a*n
def phi (y r a n : ℝ) := P.raw y r a n * P.bi
def smallDiv (r n : ℝ) :=
  m r^2-P.B 0 r*2*(2/5)*P.R*P.ui+(P.B 0 r^2-m r^2)*P.bₐ 0+
    P.a₁ 0 r*P.g*P.Q^2*P.ui*P.di/16+(4/25)*P.ui^2*P.R₂ 0+
    P.h*P.c*(1-P.g*P.g)*n/2

theorem low_factor (r n : ℝ) : P.raw 0 r 0 n = r^2+P.g*P.smallDiv r n := by
  unfold raw X smallDiv r' ρ a₂ L
  ring

def Bd := (-63/125)*P.η + 63/100*P.ω
def Ed := (63/100 - (-63/125)*P.g*P.li)*2*P.α
def Yd := (P.Bd-(-63/125))*P.l*2*P.c*P.U
def Xd (a r : ℝ) :=
  2*P.r' a r*(63/100)+2*m r*(-63/125)*P.g-P.Bd*2*(2/5)*P.ρ*(1-a)*P.ui+
    ((2*P.B a r*P.Bd-2*m r*(-63/125))*P.g+2*r*(63/100)-2*P.r' a r*(63/100))*P.bₐ a+
    P.Ed*P.a₂ a
def Xdd (a : ℝ) :=
  (63/100)^2+(-63/125)^2*P.g+(P.Bd^2-(-63/125)^2)*P.g*P.bₐ a

def curve (y₀ a n : ℝ) : Quadratic :=
  let r := rad P.g y₀
  ⟨P.phi y₀ r a n, (P.Xd a r+P.Yd*y₀-P.Y a r)*P.bi, (P.Xdd a-P.Yd)*P.bi⟩

theorem curve_identity (y₀ a n t : ℝ) :
    (P.curve y₀ a n).val t = P.phi (y₀-t) (rad P.g (y₀-t)) a n := by
  let r := rad P.g y₀
  have he : rad P.g (y₀-t) = r + 63/100*t := by unfold r rad;ring
  have hm : m (r+63/100*t) = m r + (-63/125)*t := by unfold m;ring
  have hr : P.r' a (r+63/100*t) = P.r' a r+63/100*t := by unfold r';ring
  have hb : P.B a (r+63/100*t) = P.B a r+P.Bd*t := by unfold B Bd; rw [hm,hr];ring
  have h₁ : P.a₁ a (r+63/100*t) = P.a₁ a r+P.Ed*t := by unfold a₁ Ed;rw [hm];ring
  have hX : P.X a (r+63/100*t) = P.X a r+P.Xd a r*t+P.Xdd a*t^2 := by
    unfold X Xd Xdd
    rw [hm,hr,hb,h₁]
    ring
  have hY : P.Y a (r+63/100*t) = P.Y a r+P.Yd*t := by
    unfold Y Yd
    rw [hm,hr,hb]
    ring
  rw [he,curve,Quadratic.val]
  simp only [phi,raw,hX,hY]
  unfold r
  ring

end Mix
end
end FixT.Trunc.Many
