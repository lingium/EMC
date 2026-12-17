module

public import FixT.TruncMixed

/-! Coefficient identities for the two mixed comparisons. The free polynomial
variable is the distance from the right endpoint, shifted by 3/40 in V. -/

@[expose] public section
namespace FixT.Trunc.Many
noncomputable section

structure Cubic extends Quadratic where
  c : ℝ

def Cubic.val (P : Cubic) (x : ℝ) := P.toQuadratic.val x + P.c*x^3

structure Fifth where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def Fifth.val (Q : Fifth) (x : ℝ) :=
  Q.a + Q.b*x + Q.c*x^2 + Q.d*x^3 + Q.e*x^4 + Q.f*x^5

def diffPoly (U : Cubic) (a b : ℝ) (V : Cubic) : Fifth :=
  let d₀ := den a
  let d₁ := -2*b/3 + a*b/3
  let d₂ := b^2/6
  let n₀ := num a
  let n₁ := b/3
  ⟨U.t*n₀-V.t*d₀,
    U.l*n₀+U.t*n₁-(V.l*d₀+V.t*d₁),
    U.q*n₀+U.l*n₁-(V.q*d₀+V.l*d₁+V.t*d₂),
    U.c*n₀+U.q*n₁-(V.c*d₀+V.q*d₁+V.l*d₂),
    U.c*n₁-(V.c*d₁+V.q*d₂), -(V.c*d₂)⟩

theorem diff_identity (U V : Cubic) (a b x : ℝ) :
    (diffPoly U a b V).val x =
      U.val x*num (a+b*x)-V.val x*den (a+b*x) := by
  simp only [diffPoly,Fifth.val,Cubic.val,Quadratic.val,num,den]
  ring

def H (g w : ℝ) := w*gammaMin g - 1/40*gammaMax g

def productPoly (g y z t w : ℝ) : Cubic :=
  let R := R₀ g y
  let u := R-(1+g)
  let h := 37/100
  let k := 7/10-96/10*g^2
  ⟨⟨P₀ g y + T₀ g y*z,
    -2*h*R-u^2-2*h*y*u-T₀ g y*t-k*z,
    (1+y)*h^2+2*h*u+k*t-w⟩, -h^2⟩

theorem product_identity (g y z t w x : ℝ) :
    (productPoly g y z t w).val x = P₀ g (y-x) + T₀ g (y-x)*(z-t*x)-w*x^2 := by
  have hr : R₀ g (y-x) = R₀ g y-37/100*x := by unfold R₀ rad;ring
  simp only [productPoly,Cubic.val,Quadratic.val,P₀,T₀,hr]
  ring

namespace Mix
variable (P : Mix)

def gapB (x : ℝ) :=
  let g := P.g
  let y := 41/40-x
  (P₀ g y+T₀ g y*z₀ g y-8/5*g*P.n*x^2)*num (H g x) -
    P.phi y (rad g y) 0 0 * den (H g x)

def gapV (x : ℝ) :=
  let g := P.g
  let w := x+3/40
  let y := 19/20-x
  let A := P.phi y (rad g y) 0 P.n
  let B := P.phi y (rad g y) (1/10) P.n
  (P₀ g y+T₀ g y*mid)*num (H g w) -
    (B+(B-A)*x*(3+70*g))*den (H g w)

def gap₀ := P.curve (41/40) 0 0
def gap₁ := P.curve (41/40) (1/10) 0
def gapDiff : Quadratic :=
  ⟨P.gap₀.t-P.gap₁.t,P.gap₀.l-P.gap₁.l,P.gap₀.q-P.gap₁.q⟩

def testB (g : ℝ) (n : ℝ) (Q : Quadratic) :=
  diffPoly (productPoly g (41/40) (z₀ g (41/40)) (45/100*(1+21*g)/4) (8/5*g*n))
    (H g 0) (gammaMin g) ⟨Q,0⟩

def coeffB := testB P.g P.n P.gap₀

def adjust (g : ℝ) (A B : Quadratic) : Cubic :=
  let k := 3+70*g
  ⟨⟨B.t,B.l+(B.t-A.t)*k,B.q+(B.l-A.l)*k⟩,(B.q-A.q)*k⟩

def coeffV :=
  diffPoly (productPoly P.g (19/20) mid 0 0) (H P.g (3/40)) (gammaMin P.g)
    (adjust P.g (P.curve (19/20) 0 P.n) (P.curve (19/20) (1/10) P.n))

theorem gapDiff_identity (x : ℝ) :
    P.gapDiff.val x = P.phi (41/40-x) (rad P.g (41/40-x)) 0 0 -
      P.phi (41/40-x) (rad P.g (41/40-x)) (1/10) 0 := by
  rw [← curve_identity,← curve_identity]
  unfold gapDiff gap₀ gap₁ Quadratic.val
  dsimp only
  ring

theorem gapB_identity (x : ℝ) : P.coeffB.val x = P.gapB x := by
  rw [coeffB,testB,diff_identity,product_identity]
  have h₁ : z₀ P.g (41/40) - 45/100*(1+21*P.g)/4*x = z₀ P.g (41/40-x) := by
    unfold z₀;ring
  have h₂ : H P.g 0 + gammaMin P.g*x = H P.g x := by unfold H;ring
  rw [h₁,h₂,Cubic.val]
  simp only [gap₀,curve_identity,gapB,zero_mul,add_zero]

theorem gapV_identity (x : ℝ) : P.coeffV.val x = P.gapV x := by
  have he (A B : Quadratic) : (adjust P.g A B).val x =
      B.val x+(B.val x-A.val x)*x*(3+70*P.g) := by
    simp only [Cubic.val,Quadratic.val,adjust];ring
  have h₂ : H P.g (3/40) + gammaMin P.g*x = H P.g (x+3/40) := by unfold H;ring
  rw [coeffV,diff_identity,product_identity,he,h₂]
  simp only [gapV,curve_identity,zero_mul,sub_zero]

end Mix
end
end FixT.Trunc.Many
