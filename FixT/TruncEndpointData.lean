module

public import FixT.TruncGamma

/-! Variables in the product comparison for eight or more colours. -/

@[expose] public section
open Real
namespace FixT.Trunc.Many
noncomputable section

def rad (g y : ℝ) := 171/1000 + 18/10*g + 63/100*(1-y)
def R₀ (g y : ℝ) := y + rad g y
def P₀ (g y : ℝ) := R₀ g y ^ 2 + y*(R₀ g y-(1+g))^2
def T₀ (g y : ℝ) := (7/10-96/10*g^2)*(y-62/100)
def ψ (y : ℝ) := 8/100+(y-1)/4
def z₀ (g y : ℝ) := 45/100*(78/1000-45/100*g+52/10*g^2+(1+21*g)*(y-1)/4)
def top : ℝ := 186/1000
def mid : ℝ := 1/8
def lo : ℝ := 181/1000
def hi : ℝ := 45/100

def expRate (j : Bool) (g h : ℝ) :=
  if j then 2+h+(1-gamma g)/h else 2*gamma g
def rateMax (j : Bool) (g h : ℝ) :=
  if j then 2+h+(1-gammaMin g)/h else 2*gammaMax g

def added (g h R : ℝ) := h*R^2+2*R*g+(2*R-2-g)*g/h
def F (j : Bool) (g y h z : ℝ) :=
  let R := R₀ g y + z
  floorNum g R y z + if j then z*added g h R else 0

def p₁ (j : Bool) (g y h : ℝ) :=
  let R := R₀ g y
  2*R+2*(y+R)*(R-(1+g)) + if j then added g h R else 0
def p₂ (j : Bool) (g y h : ℝ) :=
  1+y+4*R₀ g y-2*(1+g) + if j then 2*h*R₀ g y + 2*g + 2*g/h else 0
def p₃ (j : Bool) (h : ℝ) := if j then 2+h else 2

def firstMargin (j : Bool) (g y : ℝ) :=
  p₁ j g y hi-rateMax j g hi*P₀ g y-T₀ g y

def endpointMargin (j : Bool) (h z g y : ℝ) :=
  let v := -(rateMax j g h)*z/2
  F j g y h z * num v^2 - (P₀ g y + T₀ g y*mid) * den v^2

end
end FixT.Trunc.Many
