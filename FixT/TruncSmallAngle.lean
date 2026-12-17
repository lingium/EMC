module

public import FixT.TruncPlaneSlope

/-! The two angular upper estimates for each of the small strips. -/

@[expose] public section

namespace FixT.Trunc
noncomputable section

structure Rotation where
  r : ℝ
  β : ℝ
  s₀ : ℝ
  l₀ : ℝ
  m₀ : ℝ

def lowRotation (s : ℕ) : Rotation :=
  if s = 3 then ⟨502/1000,566/1000,785/1000,505/1000,11/100⟩
  else if s = 4 then ⟨45/100,49/100,9/10,66/100,12/100⟩
  else if s = 5 then ⟨43/100,43/100,101/100,79/100,12/100⟩
  else ⟨405/1000,393/1000,1103/1000,909/1000,118/1000⟩

def highRotation (s : ℕ) : Rotation :=
  let r := (plane s).r
  if s = 3 then ⟨r,83/100,615/1000,13/100,2/100⟩
  else if s = 4 then ⟨r,65/100,735/1000,37/100,1/10⟩
  else if s = 5 then ⟨r,57/100,82/100,495/1000,11/100⟩
  else ⟨r,485/1000,93/100,66/100,12/100⟩

def Rotation.angle (R : Rotation) (s : ℕ) : Angle :=
  ⟨R.r,R.s₀,R.l₀,R.m₀,(1-R.β^2)/(1+R.β^2),2*R.β/(1+R.β^2),
    p s*(1-p s)/((1-x s)*unit s),0⟩

def rotation (s : ℕ) (e : Bool) := if e then highRotation s else lowRotation s
def angle (s : ℕ) (e : Bool) := (rotation s e).angle s

def correction (s : ℕ) (a : ℝ) :=
  let W := smallW s false
  (W.g^3*W.V*(1-a) + W.E*(1-a)^2-W.g*(1-W.g)*W.C*W.ρ*(1-a)) / unit s^2

def angular (s : ℕ) (P : Angle) (a L y : ℝ) :=
  let c := 1-x s
  let g := p s
  let ℓ := 1-a
  P.bound g (c*unit s) c (c*(1-g*rho s*ℓ)) (rho s*ℓ/unit s)
    (correction s a) L (-(a * P.reserve c)) y

def tilt (s : ℕ) (e : Bool) :=
  (angle s e).coefficient (p s) ((1-x s)*unit s) (1-x s)
def fee (s : ℕ) (e : Bool) := 2*(angle s e).h*(1-x s)
def intercept (s : ℕ) (e : Bool) (a : ℝ) := angular s (angle s e) a 0 0
def ceiling (s : ℕ) (e : Bool) (a n y : ℝ) :=
  intercept s e a + tilt s e * y + fee s e * envelope s a n

def angleChecks (s : ℕ) (e : Bool) : Prop :=
  let P := angle s e
  P.Valid ∧ 0 < fee s e ∧ P.m ≤ P.d ∧ 0 < tilt s e

variable {s : ℕ} {a n y L : ℝ}

set_option maxHeartbeats 4000000 in
theorem angle_checks (hs : 3 ≤ s) (hs' : s ≤ 6) (e : Bool) : angleChecks s e := by
  rcases (show s=3 ∨ s=4 ∨ s=5 ∨ s=6 by omega) with rfl|rfl|rfl|rfl <;> cases e <;>
    norm_num [angleChecks,angle,rotation,lowRotation,highRotation,plane,Rotation.angle,
      fee,tilt,Angle.h,Angle.d,Angle.cut,Angle.α,Angle.coefficient,Angle.slope,
      unit,rho,baseMass,odds,p,x,q]
  all_goals constructor <;> norm_num

theorem angular_le (hs : 3 ≤ s) (hs' : s ≤ 6) (e : Bool) (h : Initial s a y n L) :
    angular s (angle s e) a L y ≤ ceiling s e a n y := by
  have hh := mul_le_mul_of_nonneg_left h.mixed (angle_checks hs hs' e).2.1.le
  unfold ceiling intercept angular tilt Angle.bound fee at *
  linarith only [hh]

theorem intercept_secant (hs : 3 ≤ s) (hs' : s ≤ 6) (e : Bool) (ha : 0 ≤ a) (ha' : a ≤ 1/10) :
    intercept s e a ≤ intercept s e 0 + 10*a*(intercept s e (1/10)-intercept s e 0) := by
  have hh : 0 ≤ (angle s e).s^2*(smallW s false).E * a * (1/10-a) / unit s^2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (small_checks hs hs' false).1.1.le) ha) (sub_nonneg.mpr ha')) (sq_nonneg _)
  unfold intercept angular Angle.bound Angle.intercept correction
  dsimp only
  linear_combination hh

end
end FixT.Trunc
