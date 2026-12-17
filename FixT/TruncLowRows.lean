module

public import FixT.TruncLowCurve

/-! Corner checks for the first truncation threshold, with the cubic correction. -/

@[expose] public section
open Real
namespace FixT.Trunc
noncomputable section

def lowR (s : ℕ) := (angle s false).r
def lowCost (s : ℕ) : ℝ :=
  if s = 3 then 12/100 else if s = 4 then 6/100 else if s = 5 then 5/100 else 51/1000
def lowA (s : ℕ) := tangentA (p s) (4/5)
def lowB (s : ℕ) := tangentB (p s) (4/5)
def lowD (s : ℕ) := (16/100)*p s
def lowLoss (s : ℕ) (a n : ℝ) := intercept s false a + fee s false * envelope s a n

def reward (s : ℕ) (a n y : ℝ) :=
  (1-lowA s+lowB s)*(y-n) -
    lowB s / divisor s false * (smallThird s false).val a y n -
    lowCost s * (smallJoint s).val a y n

def edgeCheck (s : ℕ) (a n y : ℝ) : Prop :=
  (lowLoss s a n + tilt s false*y)/expLo 16 (lowD s-y) <
    (lowR s+y)^2 * (1-lowD s+reward s a n y)

def lowCorner (s : ℕ) (a n : ℝ) : Prop :=
  tinyCheck (lowR s) (lowLoss s a n) (tilt s false) ∧
    edgeCheck s a n (1/4) ∧ edgeCheck s a n (72/100)

def lowChecks (s : ℕ) : Prop :=
  0 < lowR s ∧ 0 < lowB s ∧ 0 < lowCost s ∧ 0 ≤ lowD s ∧
    lowCorner s 0 0 ∧ lowCorner s 0 (smallN s) ∧
      lowCorner s (1/10) 0 ∧ lowCorner s (1/10) (smallN s)

variable {s : ℕ} {a n y : ℝ}

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 3000 in
theorem low_checks (hs : 3 ≤ s) (hs' : s ≤ 6) : lowChecks s := by
  rcases (show s=3 ∨ s=4 ∨ s=5 ∨ s=6 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [lowChecks,lowCorner,tinyCheck,positiveQuad,edgeCheck,reward,
      lowCost,lowR,lowA,lowB,lowD,lowLoss,expLo,num,den,tangentA,tangentB,logRatio4,
      smallThird,smallJoint,divisor,smallW,smallN,smallξ,smallζ,neg₀,neg₁,thirdBox,jointBox,
      Box.scale,Box.val,Weighted.box,Weighted.M,Weighted.K,Weighted.H,Weighted.R₀,
      Weighted.R₁,Weighted.k,Weighted.h₀,Weighted.ρ₀,Weighted.negSlope,Weighted.N,
      Weighted.tangent,Weighted.posCost,Weighted.posLin,Weighted.posQuad,Weighted.U,
      intercept,angular,correction,angle,rotation,lowRotation,Rotation.angle,
      fee,tilt,Angle.bound,Angle.intercept,Angle.bias,Angle.reserve,
      Angle.h,Angle.d,Angle.cut,Angle.α,Angle.coefficient,Angle.slope,envelope,
      Weighted.E,Weighted.V,Weighted.eps,coeff₀,coeff₁,chiMax,fourthFactor,
      unit,rho,baseMass,odds,p,x,q,max_def,min_def]

def Box.slopeY (B : Box) (a n : ℝ) := B.V + a*B.AV + 2*B.D*B.T*n

theorem Box.quadratic (B : Box) (a n y : ℝ) :
    B.val a y n = B.val a 0 n + B.slopeY a n*y + B.D*y^2 := by
  unfold val slopeY
  ring

theorem divisor_pos (hs : 3 ≤ s) (hs' : s ≤ 6) (e : Bool) : 0 < divisor s e := by
  have h := small_checks hs hs' e
  exact mul_pos h.2.2.2.2.1 (pow_pos h.1.2.1 3)

private theorem edge_lt (h : edgeCheck s a n y) (ht : tinyCheck (lowR s) (lowLoss s a n) (tilt s false))
    (hd : 0 ≤ lowD s) (hr : 0 < lowR s) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    ratioExp (lowD s) (lowR s) (lowLoss s a n) (tilt s false) y < 1-lowD s+reward s a n y := by
  have hnum : 0 ≤ lowLoss s a n + tilt s false*y := by
    have h₁ := ht.1
    have h₂ := ht.2.1
    positivity
  have hq := exp_upper (by decide : 0 < 16) (show y-lowD s ≤ (↑(16:ℕ) : ℝ) by norm_num;linarith)
  rw [neg_sub] at hq
  rw [ratioExp,div_lt_iff₀ (by positivity),mul_comm (1- _ + _)]
  have hm := mul_le_mul_of_nonneg_right hq hnum
  rw [one_div,inv_mul_eq_div] at hm
  exact hm.trans_lt h

theorem corner_gap (hs : 3 ≤ s) (hs' : s ≤ 6)
    (h : lowCorner s a n) (hy : 1/4 ≤ y) (hy' : y ≤ 72/100) :
    ratioExp (lowD s) (lowR s) (lowLoss s a n) (tilt s false) y < 1-lowD s+reward s a n y := by
  let P := smallThird s false
  let J := smallJoint s
  let b := lowB s / divisor s false
  let c := lowCost s
  let x := 1-lowD s+reward s a n 0
  let z := 1-lowA s+lowB s-b*P.slopeY a n-c*J.slopeY a n
  let k := -(b*P.D+c*J.D)
  have he (y : ℝ) : 1-lowD s+reward s a n y = x+z*y+k*y^2 := by
    unfold x z k b c P J reward
    rw [Box.quadratic (smallThird s false) a n y,Box.quadratic (smallJoint s) a n y]
    ring
  obtain ⟨hr,hb,hc,hd,_⟩ := low_checks hs hs'
  have hp : 0 ≤ P.D := by change 0 ≤ 3*(smallW s false).γ^2*(unit s^2)^2;positivity
  have hj : 0 ≤ J.D := by change 0 ≤ 3*(smallW s true).γ^2*(unit s^2)^2;positivity
  have hk : k ≤ 0 := neg_nonpos.mpr (add_nonneg
    (mul_nonneg (div_nonneg hb.le (divisor_pos hs hs' false).le) hp) (mul_nonneg hc.le hj))
  rw [he]
  apply ratio_endpoints hr.le h.1 hk hy hy'
  · rw [← he]
    exact edge_lt h.2.1 h.1 hd hr (by norm_num) (by norm_num)
  · rw [← he]
    exact edge_lt h.2.2 h.1 hd hr (by norm_num) (by norm_num)

end
end FixT.Trunc
