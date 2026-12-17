module

public import FixT.TruncSmallCap

/-! Joint bound on middle mass and negative variance, and the cubic loss. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section

def positiveQuad (a b c N : ℝ) : Prop :=
  0 < a ∧ 0 < a + b*N + c*N^2 ∧
    (0 ≤ b ∨ c ≤ 0 ∨ b+2*c*N ≤ 0 ∨ b^2 < 4*a*c)

theorem positiveQuad.eval {a b c N : ℝ} (h : positiveQuad a b c N)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ N) : 0 < a + b*x + c*x^2 := by
  obtain ⟨hl,hr,hh⟩ := h
  by_cases hc : c ≤ 0
  · have h' := box_strict (f := fun t => -a + (-b)*t + (-c)*t^2)
      hx hx' (neg_nonneg.mpr hc) (fun _ => rfl) (by linarith : -a + (-b)*0 + (-c)*0^2 < 0)
      (by linarith)
    linarith
  have hp := lt_of_not_ge hc
  rcases hh with hh|hh|hh|hh
  · positivity
  · exact (hc hh).elim
  · have hn : b+c*(x+N) ≤ 0 := by linarith only [hh,mul_le_mul_of_nonneg_left hx' hp.le]
    linarith only [hr,mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr hx')]
  · apply pos_of_mul_pos_right _ hp.le
    linarith only [hh,sq_nonneg (b+2*c*x)]

namespace Box
variable (B : Box)

def scale (u : ℝ) : Box :=
  ⟨B.const,B.linear,B.E,u*B.V,u*B.N,u*B.AV,u*B.AN,B.D*u^2,B.T⟩

theorem scale_val (u a y n : ℝ) :
    (B.scale u).val a y n = B.val a (u*y) (u*n) := by
  unfold val scale; dsimp only;ring

def rectangle (a l r N z : ℝ) : Prop :=
  B.val a l 0 < z ∧ B.val a l N < z ∧ B.val a r 0 < z ∧ B.val a r N < z

theorem rect {a v n l r N z : ℝ}
    (hD : 0 ≤ B.D) (hl : l ≤ v) (hr : v ≤ r) (hn : 0 ≤ n) (hv : n ≤ N)
    (hc : B.rectangle a l r N z) : B.val a v n < z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have hh := B.along hD hl hr a 0 1 0 0 (z := z) (by simpa using h₁) (by simpa using h₃)
  have hd := B.along hD hl hr a 0 1 N 0 (z := z) (by simpa using h₂) (by simpa using h₄)
  simpa using B.along hD hn hv a v 0 0 1 (z := z) (by simpa using hh) (by simpa using hd)

def cutTest (v N A d : ℝ) : Prop :=
  B.linear+B.AV*v < 0 ∧ B.linear+B.AV*v+B.AN*N < 0 ∧
  positiveQuad (-(B.const+A*B.linear+v*B.V+A*v*B.AV+B.D*v^2))
    (-(B.N-d*B.linear-d*v*B.AV+A*B.AN+2*B.D*v*B.T))
    (d*B.AN-B.D*B.T^2) N

theorem cut {a v n N A d : ℝ}
    (hE : B.E = 0) (hn : 0 ≤ n) (hn' : n ≤ N) (ha : A ≤ a+d*n)
    (hc : B.cutTest v N A d) : B.val a v n < 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := hc
  have hle : B.linear+B.AV*v+B.AN*n < 0 := by
    rcases le_total 0 B.AN with h|h
    · linarith only [h₂,mul_le_mul_of_nonneg_left hn' h]
    · linarith only [h₁,mul_nonpos_of_nonpos_of_nonneg h hn]
  rw [val,hE]
  linarith only [h₃.eval hn hn',mul_le_mul_of_nonpos_left ha hle.le]

end Box

def smallJoint (s : ℕ) := (jointBox s (smallW s true)).scale (unit s^2)
def smallThird (s : ℕ) (e : Bool) := (thirdBox s (smallW s e)).scale (unit s^2)
def divisor (s : ℕ) (e : Bool) := (smallW s e).tangent * unit s^3
def cubeCap (s : ℕ) := 342/1000 - 3/8 * p s

def thirdDiff (s : ℕ) : Box :=
  let B := smallThird s true
  { B with N := B.N + divisor s true, const := B.const - divisor s true * cubeCap s }

def jointChecks (s : ℕ) : Prop :=
  let J := smallJoint s
  let D := thirdDiff s
  J.cutTest (72/100) (smallN s) (smallA s) (smallD s) ∧
    J.cutTest (1021/1000) (smallN s) (smallA s) (smallD s) ∧
    D.rectangle 0 (72/100) (1021/1000) (smallN s) 0 ∧
    D.rectangle (1/10) (72/100) (1021/1000) (smallN s) 0

variable {s : ℕ} {y a n H : ℝ}

set_option maxHeartbeats 7000000 in
theorem joint_checks (hs : 3 ≤ s) (hs' : s ≤ 6) : jointChecks s := by
  rcases (show s=3 ∨ s=4 ∨ s=5 ∨ s=6 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [jointChecks,thirdDiff,cubeCap,smallJoint,smallThird,divisor,
      smallA,smallD,smallN,smallζ,smallξ,unit,smallW,jointBox,thirdBox,neg₀,neg₁,
      Box.cutTest,positiveQuad,Box.rectangle,Box.scale,Box.val,
      Weighted.box,Weighted.E,Weighted.U,Weighted.M,Weighted.K,Weighted.H,Weighted.R₀,
      Weighted.R₁,Weighted.k,Weighted.h₀,Weighted.ρ₀,Weighted.negSlope,Weighted.N,
      Weighted.tangent,Weighted.posCost,Weighted.posLin,Weighted.posQuad,Weighted.V,Weighted.eps,
      fourthFactor,chiMax,rho,baseMass,x,q,p,odds,max_def,min_def]

theorem joint_box_nonneg (hs : 3 ≤ s) (hs' : s ≤ 6) (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hh : let W := smallW s true
      let m := smallξ s * min W.lam (W.tangent/smallζ s)
      0 ≤ W.expectation a (W.U^2*y/(1-a)) (W.U^2*n/(1-a))
        (W.posCost W.U - m*a) (W.negCost (chiMax s) a)) :
    0 ≤ (smallJoint s).val a y n := by
  let W := smallW s true
  let m := smallξ s * min W.lam (W.tangent/smallζ s)
  let B := W.box (W.posCost W.U) (-m) (neg₀ s W) (neg₁ W) W.M
  have hE : 0 < B.E := (small_checks hs hs' true).1.1
  have hb : 0 ≤ B.val a (unit s^2*y) (unit s^2*n) := by
    have hrate : W.negCost (chiMax s) a = neg₀ s W + neg₁ W*a :=
      by unfold Weighted.negCost neg₀ neg₁; ring
    unfold B
    rw [W.box_val,← hrate,neg_mul,← sub_eq_add_neg]
    exact W.of_expectation (by linarith) hh
  rw [smallJoint,Box.scale_val]
  change 0 ≤ ({ B with linear := B.linear+B.E,E := 0 } : Box).val a _ _
  simp only [Box.val] at hb ⊢
  linarith only [hb,mul_nonneg hE.le (mul_nonneg ha (show 0 ≤ 1-a by linarith))]

theorem joint_bound (hs : 3 ≤ s) (hs' : s ≤ 6) (hy : 72/100 ≤ y) (hy' : y ≤ 1021/1000)
    (hn : 0 ≤ n) (hn' : n ≤ smallN s) (h : 0 ≤ (smallJoint s).val a y n) :
    a+smallD s*n ≤ smallA s := by
  by_contra! hh
  obtain ⟨h₁,h₂,_⟩ := joint_checks hs hs'
  have hD : 0 ≤ (smallJoint s).D := by
    change 0 ≤ 3*(smallW s true).γ^2 * (unit s^2)^2
    positivity
  have h₃ := (smallJoint s).cut rfl hn hn' hh.le h₁
  have h₄ := (smallJoint s).cut rfl hn hn' hh.le h₂
  have hv := (smallJoint s).along hD hy hy' a 0 1 n 0 (z := 0)
    (by simpa using h₃) (by simpa using h₄)
  simp only [one_mul,zero_add,zero_mul,add_zero] at hv
  exact h.not_gt hv

theorem cube_bound (hs : 3 ≤ s) (hs' : s ≤ 6) (hy : 72/100 ≤ y) (hy' : y ≤ 1021/1000)
    (ha : 0 ≤ a) (ha' : a ≤ 1/10) (hn : 0 ≤ n) (hn' : n ≤ smallN s)
    (h : divisor s true*(y-n-H) ≤ (smallThird s true).val a y n) :
    y-H ≤ cubeCap s := by
  obtain ⟨_,_,h₁,h₂⟩ := joint_checks hs hs'
  have hD : 0 ≤ (thirdDiff s).D := by
    change 0 ≤ 3*(smallW s true).γ^2 * (unit s^2)^2
    positivity
  have hc := small_checks hs hs' true
  have hE : 0 ≤ (thirdDiff s).E := hc.1.1.le
  have hp : 0 < divisor s true := mul_pos hc.2.2.2.2.1 (pow_pos hc.1.2.1 3)
  have hh := (thirdDiff s).middle hE ha ha'
    ((thirdDiff s).rect hD hy hy' hn hn' h₁) ((thirdDiff s).rect hD hy hy' hn hn' h₂)
  unfold thirdDiff at hh
  simp only [Box.val] at hh h
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,h]

end
end FixT.Trunc
