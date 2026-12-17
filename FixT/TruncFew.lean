module

public import FixT.TruncLow

/-!
# Scalar contradiction for four through seven colours

All inputs are scalar limit inequalities. The clipping cost and the
third moment are kept as separate variables. No choice of parameters or
numerical comparison is required of the caller.
-/

@[expose] public section

open Real
namespace FixT.Trunc
noncomputable section

def jointInput (s : ℕ) (a y n : ℝ) : Prop :=
  let W := smallW s true
  let m := smallξ s * min W.lam (W.tangent/smallζ s)
  0 ≤ W.expectation a (W.U^2*y/(1-a)) (W.U^2*n/(1-a))
    (W.posCost W.U - m*a) (W.negCost (chiMax s) a)

def thirdInput (s : ℕ) (a y n H : ℝ) (e : Bool) : Prop :=
  let W := smallW s e
  divisor s e*(y-n-H) ≤ W.value a (W.U^2*y) (W.U^2*n)
    (W.posCost W.U) (W.negCost (chiMax s) a) W.M

theorem third_input {s : ℕ} {a y n H : ℝ} {e : Bool} (h : thirdInput s a y n H e) :
    divisor s e*(y-n-H) ≤ (smallThird s e).val a y n := by
  rw [smallThird,Box.scale_val,thirdBox,Weighted.box_val,zero_mul,add_zero]
  have he : neg₀ s (smallW s e) + neg₁ (smallW s e)*a =
      (smallW s e).negCost (chiMax s) a := by unfold Weighted.negCost neg₀ neg₁; ring
  rw [he]
  exact h

/-- Scalar data needed when the normalized variance is at most 0.72. -/
structure Low (s : ℕ) (a y n L H : ℝ) : Prop where
  floor : (lowR s+y)^2 * exp (-y) ≤ angular s (angle s false) a L y
  improved : (lowR s+y)^2 * exp (-(n+lowA s*(y-n)-lowB s*H)) ≤
    angular s (angle s false) a L y

/-- Scalar data at amplification 4/3 when the normalized variance is larger. -/
structure High (s : ℕ) (a y n L H Z τ : ℝ) : Prop where
  head : headGap s n ≤ 1-p s-y+3*Z
  pos : 0 ≤ Z
  cubic : Z ≤ (4/3)*(y-H)
  cost : 0 ≤ τ
  cost_le : τ ≤ capCost (1/3) (plane s).γ (plane s).a (plane s).b Z (y-H)
  slope : let F := plane s
    (F.base y Z + rate F.g (1/3) F.γ (F.R y Z)*τ)*exp (-(F.γ*(y+2*Z)+τ)) ≤
      angular s (angle s true) a L y

variable {s : ℕ} {a y n L H Z τ : ℝ}

theorem low_false (hs : 3 ≤ s) (hs' : s ≤ 6) (h : Initial s a y n L)
    (hn : n ≤ smallN s) (hy : y ≤ 72/100) (hj : 0 ≤ (smallJoint s).val a y n)
    (h₃ : thirdInput s a y n H false) (hL : Low s a y n L H) : False := by
  rcases le_total y (1/4) with ht|ht
  · exact (tiny hs hs' h hn ht).not_ge hL.floor
  obtain ⟨hr,hb,hc,_⟩ := low_checks hs hs'
  have hd := divisor_pos hs hs' false
  have hh := mul_le_mul_of_nonneg_left (third_input h₃) (div_pos hb hd).le
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne'] at hh
  let u := n+lowA s*(y-n)-lowB s*H
  have he : 1-lowD s+reward s a n y ≤ exp (y-lowD s-u) := by
    apply le_trans _ (add_one_le_exp _)
    unfold u reward
    linarith only [hh,mul_nonneg hc.le hj]
  have hx := sub_neg.mp (mid_compare hs hs' h hn ht hy)
  rw [ratioExp,div_lt_iff₀ (sq_pos_of_pos (show 0 < lowR s+y by linarith))] at hx
  have hu : (lowR s+y)^2*exp (-u) ≤ lowLoss s a n + tilt s false*y := by
    apply hL.improved.trans
    have hn' := angular_le hs hs' false h
    unfold lowLoss ceiling at *
    linarith only [hn']
  rw [sub_eq_add_neg (y-lowD s) u,exp_add] at he
  linarith only [hx,mul_le_mul_of_nonneg_right he (sq_nonneg (lowR s+y)),
    mul_le_mul_of_nonneg_left hu (exp_pos (y-lowD s)).le]

theorem high_false (hs : 3 ≤ s) (hs' : s ≤ 6) (h : Initial s a y n L)
    (hn : n ≤ smallN s) (hy : 72/100 ≤ y) (hj : 0 ≤ (smallJoint s).val a y n)
    (h₃ : thirdInput s a y n H true) (hL : High s a y n L H Z τ) : False := by
  have hy' := (h.fine (small_basics hs hs').1 hn).le
  have ha := joint_bound hs hs' hy hy' h.neg hn hj
  have hcap := cube_bound hs hs' hy hy' h.middle h.small h.neg hn (third_input h₃)
  have htop : cubeCap s = (plane s).cubicCap := by
    rw [cubeCap,Plane.cubicCap,(roof_checks hs hs').1]
  rw [htop] at hcap
  have hz : Z ≤ (plane s).top :=
    hL.cubic.trans (mul_le_mul_of_nonneg_left hcap (by norm_num))
  have ht : τ ≤ (plane s).τ Z := by
    rw [Plane.tau_cap]
    apply hL.cost_le.trans
    have hb : 0 < (plane s).b := (plane_constants hs hs').2.2.2.2.2.2.2.2.1
    unfold capCost
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left hcap (by norm_num)) le_rfl) (by positivity))
  exact high_inconsistent hs hs' h hy hn ha hL.head hL.pos hz hL.cost ht hL.slope

theorem few_false (hs : 3 ≤ s) (hs' : s ≤ 6) (h : Initial s a y n L)
    (hc : capInput s a y n) (hj : jointInput s a y n)
    (h₃ : ∀ e : Bool, thirdInput s a y n H e)
    (hl : y ≤ 72/100 → Low s a y n L H)
    (hh : 72/100 ≤ y → ∃ Z τ, High s a y n L H Z τ) : False := by
  have hn := (small_negative hs hs' h hc).le
  have hJ := joint_box_nonneg hs hs' (y := y) (n := n) h.middle h.small hj
  rcases le_total y (72/100) with hy|hy
  · exact low_false hs hs' h hn hy hJ (h₃ false) (hl hy)
  obtain ⟨Z,τ,hH⟩ := hh hy
  exact high_false hs hs' h hn hy hJ (h₃ true) hH

end
end FixT.Trunc
