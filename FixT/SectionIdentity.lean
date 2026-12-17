module

public import FixT.SectionForm

/-! Identification of the ten coefficients with the marked-section
inequality. All five parameters are free in this identity. -/

@[expose] public section
namespace FixT.Cap
noncomputable section

def variance (k e w i x y z t : ℝ) :=
  k*x^2 + e*y^2 + w*z^2 + i*t^2 - (k*x+e*y+w*z+i*t)^2

def sectionValue (g b c C ρ a β η : ℝ) :=
  let Q := 1+g
  let u := 1-g
  let d := 1-g*g
  let h : ℝ := 5/4
  let χ := g*d/4
  let π := g*Q*h/4+g*u/20
  let ε := g*ρ
  let V := C-(C-1)*ε
  let r := d*ρ
  let M := Q*(1+C)
  let l := 1-a
  let m := β+C*η
  let k := (1-b)*l-β
  let e := Q*β
  let w := Q*η
  let i := a-η-g*β
  let B := (1-c)*(d^2*m+u*g^2*C-χ)
  let S := (m-1/4)*(b*l-g*η)+6/5*η*(h+B/2-Q*m+ρ*l-3/10-3/10*g*(1-Q*η))
  let H := variance k e w i (5*M) (-6*u*C-Q*C-u) (18-6*u*C^2) (-6)
  let I := variance k e w i M (Q*C+u) 2 6
  let Z := C*m+d*(Q*η*((1+C)*k-u*C*m)+i*((1+C)*k+(Q*C+u)*β)) -
    u*g^2*C^2*η-g*(H+19*I)/456+(C*ρ-g^2*V)*l+ε*ρ*l^2
  (2*Q*h-1-g*C-χ+r/5)*Z + d*(2*h*r*a*l-a*π-(1-ε)*(l*(Q*h^2+B*h)+7/10*B^2/4)) +
    g*(1+C)*(d*S-g*(d*V*l-Z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem section_identity (g b c C ρ a β η : ℝ) :
    (sectionForm g b c C ρ).atPoint a β η = sectionValue g b c C ρ a β η := by
  unfold Form.atPoint sectionForm sectionValue
  dsimp only [variance]
  ring

end
end FixT.Cap
