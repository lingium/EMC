module

public import FixT.TruncAngle
public import FixT.ShiftVariance

/-! Expected angular inequality for normalized first and conditional components. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc
noncomputable section

variable {V : Edge} {z g : ℝ} {w : Weights} {Z F : Edge → ℝ}
  {b c bₐ μ R L E : ℝ}

/-- The normalization μ is the opposite of the mean of Z. -/
structure Common (z g : ℝ) (V : Edge) (w : Weights) (Z F : Edge → ℝ)
    (b c bₐ μ R L linZ : ℝ) : Prop where
  meanZ : bern z V Z = -μ
  product : bern z V (fun A => lin g V w A * Z A) = variance g V w
  meanF : bern z V F = 1-bₐ
  first : bern z V (fun A => F A * lin g V w A) = b * variance g V w
  mixed : bern z V (fun A => F A * lin g V w A * Z A) = (1-c)*variance g V w - c*L
  square : bern z V (fun A => Z A ^ 2) + linZ * bern z V (fun A => F A * Z A) ≤
    (1+g*(1-g)-g^3) * variance g V w + R

namespace Angle

variable (P : Angle)

def intercept (bₐ μ R : ℝ) := P.cut^2 + P.m^2 - 2*P.s*P.d*μ + P.s^2*R - bₐ*P.bias

def coefficient (g b c : ℝ) :=
  1+(P.s-P.l)^2 + (g*(1-g)-g^3)*P.s^2 + 2*b*P.slope - 2*P.h*(1-c)

def bound (g b c bₐ μ R L E y : ℝ) :=
  P.intercept bₐ μ R + E + P.coefficient g b c*y + 2*P.h*c*L

theorem expand (w z F : ℝ) :
    P.cert w z F + (max (P.r-w) 0)^2 =
      (P.r^2+P.d^2) + (1+P.l^2)*w^2 - (2*P.r + 2*P.l*P.d)*w +
      2*P.s*P.d*z - 2*P.s*P.l*(w*z) +
      P.s^2*(z^2+P.linZ*(F*z)) - 2*P.h*(F*w*z) +
      2*P.slope*(F*w) + P.bias*F := by
  unfold cert
  rcases le_total w P.r with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

theorem angular_moment (he : g*(1-z) = z) (h : Common z g V w Z F b c bₐ μ R L P.linZ)
    (hc : -E ≤ bern z V (fun A => P.cert (lin g V w A) (Z A) (F A))) :
    moment z g V w P.r ≤ P.bound g b c bₐ μ R L E (variance g V w) := by
  let Y := lin g V w
  have hx : bern z V (fun A => P.cert (Y A) (Z A) (F A)) + moment z g V w P.r =
      (P.r^2+P.d^2) + (1+P.l^2)*variance g V w - (2*P.r + 2*P.l*P.d)*0 +
      2*P.s*P.d*(-μ) - 2*P.s*P.l*variance g V w +
      P.s^2*(bern z V (fun A => Z A^2) + P.linZ * bern z V (fun A => F A * Z A)) -
      2*P.h*((1-c)*variance g V w - c*L) +
      2*P.slope*(b*variance g V w) + P.bias*(1-bₐ) := by
    unfold moment Y
    rw [← bern_add]
    simp only [P.expand,bern_add,bern_sub,bern_mul,bern_const,h.meanZ,h.product,
      h.meanF,h.first,h.mixed,lin_second he,lin_mean he]
    rfl
  have hh := mul_le_mul_of_nonneg_left h.square (sq_nonneg P.s)
  unfold Y at hx
  unfold bound intercept coefficient
  unfold bias at hx ⊢
  linarith only [hc,hx,hh]

end Angle

def weights (T : Table) (s : ℕ) (V : Edge) (U : ℝ) (i : ℕ) :=
  U⁻¹ * slope (p (s+1)) V (T.J s) i

def scaledZ (T : Table) (s : ℕ) (V : Edge) (U : ℝ) (A : Edge) :=
  U⁻¹ * T.Z s V A

def rest (T : Table) (s : ℕ) (V : Edge) (U : ℝ) :=
  let g := p s
  U⁻¹^2 * (g^3*T.secondMoment s V + (g⁻¹^2-(1-g)-g^3)*T.meanJ s V^2 -
    (1-g)*odds s*T.meanJ s V)

variable {s : ℕ} {U : ℝ}

theorem weights_eq (hs : 3 ≤ s) (T : Table) (V : Edge) (U : ℝ) :
    lin (p s) V (weights T s V U) =
      fun A => U⁻¹ * first (p (s+1)) V (T.J s) A := by
  obtain ⟨hz,hz',he,_⟩ := conditional_bias hs
  rw [first_eq_lin hz hz' he]
  funext A
  simp only [lin,weights,mul_assoc,mul_sum]

theorem weights_var (hs : 3 ≤ s) (T : Table) (V : Edge) (U : ℝ) :
    variance (p s) V (weights T s V U) = U⁻¹^2*T.linearEnergy s V := by
  obtain ⟨hz,hz',he,_⟩ := conditional_bias hs
  rw [variance,Table.linearEnergy,energy_sum hz hz' he]
  simp only [weights,mul_pow,← mul_sum]
  ring

theorem c_pos (hs : 3 ≤ s) : 0 < 1-x s := by
  linarith only [(phase_bounds hs).2,(probs hs).2.2,(probs hs).1]

theorem F_eq (hs : 3 ≤ s) (T : Table) (A : Edge) :
    T.F s A = (1-x s)*(odds s + T.J s A) := by
  rw [Table.F,odds,mul_add,mul_div_cancel₀ _ (c_pos hs).ne']

theorem finite_common (hs : 3 ≤ s) (hU : 0 < U) (T : Table) (V : Edge) :
    let g := p s
    let c := 1-x s
    Common (p (s+1)) g V (weights T s V U) (scaledZ T s V U) (T.F s)
      (c*U) c (c*(1-T.meanJ s V)) (U⁻¹*T.meanJ s V/g) (rest T s V U)
      (-(U⁻¹^2*T.mixed s V)) (g*(1-g)/(c*U)) := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  let z := p (s+1)
  let X := first z V (T.J s)
  let Z := T.Z s V
  have hprod : bern z V (fun A => X A * Z A) = T.linearEnergy s V :=
    response_first hz hz' he hg V (T.J s)
  have hinner : bern z V (fun A => X A * T.J s A) = T.linearEnergy s V :=
    first_inner hz hz' V (T.J s)
  have hm : bern z V X = 0 := first_zero hz hz' V (T.J s)
  dsimp only
  constructor
  · unfold scaledZ
    rw [bern_mul,T.mean_Z hs]; ring
  · rw [weights_eq hs,weights_var hs]
    have hxy (A : Edge) : U⁻¹*X A * scaledZ T s V U A = U⁻¹^2*(X A*Z A) := by
      unfold scaledZ Z; ring
    change bern z V (fun A => U⁻¹*X A * scaledZ T s V U A) = _
    simp only [hxy,bern_mul,hprod]
  · unfold Table.F Table.meanJ
    rw [bern_add,bern_const,bern_mul]
    ring
  · rw [weights_eq hs,weights_var hs]
    have hxy (A : Edge) : T.F s A * (U⁻¹*X A) =
        (x s*U⁻¹)*X A + ((1-x s)*U⁻¹)*(X A*T.J s A) := by rw [Table.F]; ring
    change bern z V (fun A => T.F s A * (U⁻¹*X A)) = _
    simp only [hxy,bern_add,bern_mul,hm,hinner]
    field_simp
    ring
  · rw [weights_eq hs,weights_var hs]
    have hxy (A : Edge) : T.F s A * (U⁻¹*X A) * scaledZ T s V U A =
        (x s*U⁻¹^2)*(X A*Z A) + ((1-x s)*U⁻¹^2)*(X A*(T.J s A*Z A)) := by
      unfold scaledZ Z; rw [Table.F]; ring
    change bern z V (fun A => T.F s A * (U⁻¹*X A) * scaledZ T s V U A) = _
    have hJ : bern z V (fun A => X A*(T.J s A*Z A)) = T.mixed s V := rfl
    simp only [hxy,bern_add,bern_mul,hprod,hJ]
    ring
  · have hsq := mul_le_mul_of_nonneg_left (T.common_square hs V) (sq_nonneg (U⁻¹))
    have hF (A : Edge) : T.F s A * scaledZ T s V U A =
        ((1-x s)*U⁻¹)*((odds s + T.J s A)*Z A) := by rw [F_eq hs];unfold scaledZ Z;ring
    rw [weights_var hs]
    simp_rw [hF]
    simp only [scaledZ,mul_pow,bern_mul]
    have hc := c_pos hs
    rw [← mul_assoc,show p s*(1-p s)/((1-x s)*U)*((1-x s)*U⁻¹) =
      U⁻¹^2*(p s*(1-p s)) by field_simp]
    unfold Z rest
    simp only [pair,← sq] at hsq
    linarith only [hsq]

end
end FixT.Trunc
