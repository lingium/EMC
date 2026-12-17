module

public import FixT.TruncFew
public import FixT.BiasRows

/-! Analytic parameters for the weighted row at eight or more colours. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section

def manyW (s : ℕ) : Weighted :=
  let g := p s
  let c := 1-x s
  ⟨g,baseMass s,c,odds s,rho s,41/50,1/6,17/100,g/10,17/10,
    2*c*(1633/1000+7/5*g-42/25*g^2)⟩

def negMax (g : ℝ) := 1/4-37/100*g
def negMin (g : ℝ) := 1/4-2/5*g
def posMax (g : ℝ) := (4+g)/5

namespace Weighted
variable (W : Weighted)

/-- Polynomial forms obtained by clearing the radius on the low state.
The temporary fourth-order factor is positive throughout this range. -/
def Npoly :=
  2*W.γ*(1-W.g)*W.r^2*(1+W.g+W.r*W.β) -
    (1-4*W.g+W.g^2)*W.γ^2*W.r^4/4
def npoly := W.lam*W.r*(1-W.g^2)^2 - (1+W.g)*W.Npoly

def checks : Prop :=
  let S := 8/5*W.γ
  let B₀ := W.lam*(W.C+1-W.g)/2-8/5*W.β
  let B₁ := W.lam*(1+W.C)/2-8/5*W.β
  let F₀ := W.α+W.g*(1-W.g)/2*W.C
  let F₁ := W.α+W.g*(1-W.g)/2*(1+W.C)-3/5*W.k
  let D₀ := B₀^2-16/25*W.R₀-4*S*F₀
  let D₁ := B₁^2-16/25*W.R₁-4*S*F₁
  0 < W.R₀ ∧ 0 < W.R₁ ∧ 0 < B₁-2*S*W.j ∧ 0 < B₀*W.R₀+2*S*W.h₀ ∧
    0 < 16*S*(16/25)*W.R₁*(F₁-B₁*W.j+S*W.j^2)-D₁^2 ∧
    0 < 16*S*(16/25)*((F₀*W.R₀+B₀*W.h₀)*W.R₀+S*W.h₀^2)-W.R₀*D₀^2 ∧
    0 < W.lam-1 ∧ 0 < W.Npoly ∧ 0 < W.npoly ∧ 0 < W.C*(1-W.g^2)-1 ∧
    0 < W.posLin-3/10 ∧ 0 < 11/1000*W.R₀-W.h₀^2

def p₀ := W.posCost (posMax W.g) + 3/100*(1-posMax W.g)
def n₀ := W.lam*W.r*(1-W.g^2)*W.g/4
def n₁ := W.npoly*W.C*(1-W.g^2)
def largeBox := W.box W.p₀ (-4/25) W.n₀ W.n₁ (11/1000)

def ceiling (a v n : ℝ) :=
  W.value a v n (W.p₀+(-4/25)*a) (W.n₀+W.n₁*a) (11/1000)

def corners (a : ℝ) : Prop :=
  let l := negMin W.g
  0 < -W.ceiling a l l ∧ 0 < -W.ceiling a (11/10) l ∧ 0 < -W.ceiling a (11/10) (11/10)

end Weighted
end
end FixT.Trunc

namespace FixT.Enclosure.Row.Holds
variable {X x y : ℝ} {R : Row}

theorem divRight (h : R.Holds X (x*(1/y))) : R.Holds X (x/y) := by
  rw [div_eq_mul_one_div];exact h

theorem square (h : R.Holds X (x*x)) : R.Holds X (x^2) := by rw [sq];exact h
theorem cube (h : R.Holds X (x^2*x)) : R.Holds X (x^3) := by rw [pow_succ];exact h
theorem fourth (h : R.Holds X (x^2*x^2)) : R.Holds X (x^4) := by
  rw [show x^4=x^2*x^2 by ring];exact h
end FixT.Enclosure.Row.Holds
