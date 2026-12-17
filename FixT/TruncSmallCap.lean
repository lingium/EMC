module

public import FixT.TruncSmallVariance

/-! The first two weighted rows bound the negative variance and positive slopes. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section

variable {s : ℕ} {a y n L m v w : ℝ}

theorem small_deficit_nonneg (hs : 3 ≤ s) (hs' : s ≤ 6)
    (hm : 0 ≤ m) (hm' : m ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ unit s^2*smallN s) :
    0 ≤ smallDeficit s m v := by
  obtain ⟨hb,hc,_⟩ := small_basics hs hs'
  obtain ⟨hU,_,_,_,_,_,_,_,_,_,_,hk,hN,_⟩ := hb
  have hh : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  let h := 35/100+p s/2
  let t : ℝ := 1/6
  let z := 1-h
  let V := unit s^2*smallN s
  let D := 3*h^2-2*h*t+t^2 + 2*t*z*(1-x s)*smallκ s/unit s
  have hD : 0 ≤ D := by
    have hz : 0 ≤ z := by unfold z h;linarith
    have ht : 0 ≤ t := by norm_num [t]
    exact add_nonneg (by linarith only [sq_nonneg (h-t),sq_nonneg h])
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hz) (c_pos hs).le) hk.le) hU.le)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have h0 : 0 ≤ smallDeficit s m 0 := by
    have he : smallDeficit s m 0 =
        (1-4*m)*smallDeficit s 0 0 + 4*m*smallDeficit s (1/4) 0 := by
      unfold smallDeficit deficitLower degreeCost; ring
    rw [he]; exact add_nonneg (mul_nonneg (by linarith) h₁) (mul_nonneg (by positivity) h₂)
  have hV : 0 ≤ smallDeficit s m V := by
    have he : smallDeficit s m V =
        (1-4*m)*smallDeficit s 0 V + 4*m*smallDeficit s (1/4) V := by
      unfold smallDeficit deficitLower degreeCost; ring
    rw [he]; exact add_nonneg (mul_nonneg (by linarith) h₃.le) (mul_nonneg (by positivity) h₄.le)
  have hp : 0 < V := by unfold V; positivity
  apply nonneg_of_mul_nonneg_right _ hp
  have hx : V*smallDeficit s m v =
      (V-v)*smallDeficit s m 0 + v*smallDeficit s m V + D*V*v*(V-v) := by
    unfold smallDeficit deficitLower degreeCost D z h t
    ring
  rw [hx]
  have hvv : 0 ≤ V-v := sub_nonneg.mpr hv'
  positivity

theorem small_positive_cap (hs : 3 ≤ s) (hs' : s ≤ 6) (hn : 0 ≤ n)
    (hm : 0 ≤ m) (hm' : m ≤ 1/4)
    (hd : let v := unit s^2 * min n (smallN s)
      let h := 35/100+p s/2
      let z := 1-h
      deficitLower (1/6) h z (p s) (baseMass s) (x (s+1)) v m ≤
        degreeCost (1/6) h z v * ((1-x s)*(unit s-w))) :
    w ≤ unit s*(1-smallκ s*min n (smallN s)) := by
  obtain ⟨hU,_,_,_,_,_,_,_,_,_,_,_,hN,_⟩ := (small_basics hs hs').1
  let v := unit s^2 * min n (smallN s)
  let h := 35/100+p s/2
  let z := 1-h
  have hv : 0 ≤ v := mul_nonneg (sq_nonneg _) (le_min hn hN.le)
  have hd' := small_deficit_nonneg hs hs' hm hm' hv
    (mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _))
  have hh : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hz : 0 < z := by unfold z h;linarith
  have hh' : 0 < h := by unfold h; linarith [(probs hs).1]
  have hp : 0 < degreeCost (1/6) h z v := by unfold degreeCost tangentCost;positivity
  have he : (1-x s)*smallκ s*v/unit s = (1-x s)*(unit s*smallκ s*min n (smallN s)) := by
    unfold v
    field_simp
  unfold smallDeficit at hd'
  dsimp only at hd hd'
  rw [he] at hd'
  apply le_of_mul_le_mul_left _ (mul_pos hp (c_pos hs))
  unfold z h
  linarith only [hd,hd']

def capInput (s : ℕ) (a y n : ℝ) : Prop :=
  smallN s ≤ n → ∀ e : Bool,
    let W := smallW s e
    0 ≤ W.expectation a (W.U^2*y/(1-a)) (W.U^2*n/(1-a))
      (W.posCost (capW s W)) (W.negCost (chiMax s) a)

theorem small_negative (hs : 3 ≤ s) (hs' : s ≤ 6) (h : Initial s a y n L)
    (hcap : capInput s a y n) : n < smallN s := by
  have hy := h.rough (small_basics hs hs').1
  by_contra! hn
  let e : Bool := decide (72/100 ≤ y)
  let W := smallW s e
  let B := cappedBox s W
  have hc := hcap hn e
  have hrate : W.negCost (chiMax s) a = neg₀ s W + neg₁ W*a := by
    unfold Weighted.negCost neg₀ neg₁; ring
  have hnon : 0 ≤ B.val a (W.U^2*y) (W.U^2*n) := by
    unfold B cappedBox
    rw [W.box_val,zero_mul,add_zero,← hrate]
    exact W.of_expectation (by linarith only [h.small]) hc
  obtain ⟨hE,_,_,h₀,h₁⟩ := (small_checks hs hs' e).1
  have hlow : (if e then W.U^2*(72/100) else W.U^2*smallN s) ≤ W.U^2*y := by
    split
    · rename_i he
      exact mul_le_mul_of_nonneg_left (of_decide_eq_true he) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (hn.trans h.order) (sq_nonneg _)
  have hhigh : W.U^2*y ≤ (if e then W.U^2*(108/100) else W.U^2*(72/100)) := by
    split
    · exact mul_le_mul_of_nonneg_left hy.le (sq_nonneg _)
    rename_i he
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun hh => he (decide_eq_true hh))) (sq_nonneg _)
  have hd : 0 ≤ B.D := by change 0 ≤ 3*W.γ^2; positivity
  exact B.exclude hE.le hd h.middle h.small hlow hhigh
    (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) (mul_le_mul_of_nonneg_left h.order (sq_nonneg _))
    h₀ h₁ hnon

end
end FixT.Trunc
