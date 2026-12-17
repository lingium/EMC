module

public import FixT.TruncBox

/-! The two rows of parameters for four through seven colours. -/

@[expose] public section

namespace FixT.Trunc
noncomputable section

def smallW (s : ℕ) (second : Bool) : Weighted :=
  let g := p s
  ⟨g,baseMass s,1-x s,odds s,rho s,
    if second then 983/1000 else 4/5,
    if second then 229/1000 else 14/100,
    21/100,(if second then 3 else 2)*(21/100)*g,
    if second then 17/10-g else 155/100,
    if second then 1516/1000+1451/1000*g else 1281/1000+1591/1000*g-293/1000*g^2⟩

def smallN (s : ℕ) : ℝ := (s+9:ℝ)/100
def smallκ (s : ℕ) : ℝ :=
  if s = 3 then 1145/1000 else if s = 4 then 113/100 else if s = 5 then 109/100 else 105/100
def smallξ (s : ℕ) : ℝ :=
  if s = 3 then 78/100 else if s = 4 then 88/100 else if s = 5 then 95/100 else 97/100
def smallζ (s : ℕ) : ℝ :=
  if s = 3 then 271/1000 else if s = 4 then 25/100 else if s = 5 then 265/1000 else 275/1000
def smallA (s : ℕ) : ℝ :=
  if s = 3 then 8/100 else if s = 4 then 9/100 else if s = 5 then 1/10 else 107/1000
def smallD (s : ℕ) : ℝ := if s = 3 then 1/4 else 2/5

def capW (s : ℕ) (W : Weighted) := W.U*(1-smallκ s*smallN s)

def neg₀ (s : ℕ) (W : Weighted) := W.lam*W.r*(1-W.g^2)*chiMax s
def neg₁ (W : Weighted) := W.negSlope*W.C/(1+W.C*W.g^2)

def cappedBox (s : ℕ) (W : Weighted) :=
  W.box (W.posCost (capW s W)) 0 (neg₀ s W) (neg₁ W) W.M

def thirdBox (s : ℕ) (W : Weighted) :=
  W.box (W.posCost W.U) 0 (neg₀ s W) (neg₁ W) W.M

def jointBox (s : ℕ) (W : Weighted) : Box :=
  let m := smallξ s * min W.lam (W.tangent/smallζ s)
  let B := W.box (W.posCost W.U) (-m) (neg₀ s W) (neg₁ W) W.M
  { B with linear := B.linear+B.E, E := 0 }

def within (s : ℕ) (second : Bool) : Prop :=
  let W := smallW s second
  let B := cappedBox s W
  let N := W.U^2*smallN s
  let l := if second then W.U^2*(72/100) else N
  let u := if second then W.U^2*(108/100) else W.U^2*(72/100)
  0 < W.E ∧ 0 < W.U ∧ 0 < smallN s ∧
    B.corners 0 l u N 0 ∧ B.corners (1/10) l u N 0

def checked (s : ℕ) (second : Bool) : Prop :=
  let W := smallW s second
  W.geometry ∧ 0 < W.N ∧ 0 < W.negSlope ∧ 0 < W.tangent ∧
    0 < W.posLin+2*min W.posQuad 0 ∧ 0 < W.lam ∧ 0 < W.r ∧
    0 < capW s W ∧ capW s W ≤ 1

set_option maxHeartbeats 10000000 in
theorem small_checks {s : ℕ} (hs : 3 ≤ s) (hs' : s ≤ 6) (e : Bool) :
    within s e ∧ checked s e := by
  rcases (show s=3 ∨ s=4 ∨ s=5 ∨ s=6 by omega) with rfl|rfl|rfl|rfl <;> cases e <;>
    norm_num [within,checked,Weighted.geometry,
      cappedBox,smallW,smallκ,smallN,capW,neg₀,neg₁,Box.corners,Box.val,
      Weighted.box,Weighted.E,Weighted.U,Weighted.M,Weighted.K,Weighted.H,Weighted.R₀,
      Weighted.R₁,Weighted.k,Weighted.h₀,Weighted.ρ₀,Weighted.negSlope,Weighted.N,
      Weighted.tangent,Weighted.posCost,Weighted.posLin,Weighted.posQuad,Weighted.V,Weighted.eps,
      fourthFactor,chiMax,rho,baseMass,x,q,p,odds,max_def,min_def]
  all_goals constructor <;> constructor <;> norm_num

end
end FixT.Trunc
