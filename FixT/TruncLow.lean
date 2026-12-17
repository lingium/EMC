module

public import FixT.TruncLowRows

/-! The low-variance comparison on the four small strips. -/

@[expose] public section
open Real LargeKT
namespace FixT.Trunc
noncomputable section

variable {s : ℕ} {a y n L : ℝ}

theorem tiny (hs : 3 ≤ s) (hs' : s ≤ 6) (h : Initial s a y n L)
    (hn : n ≤ smallN s) (hy : y ≤ 1/4) :
    angular s (angle s false) a L y < (lowR s+y)^2*exp (-y) := by
  obtain ⟨_,_,_,_,_,h₁,_,h₂⟩ := low_checks hs hs'
  have hy₀ := h.neg.trans h.order
  have hl := tiny_compare h₁.1 hy₀ hy
  have hr := tiny_compare h₂.1 hy₀ hy
  have hfee := (angle_checks hs hs' false).2.1
  obtain ⟨_,_,_,h₀,hc,_⟩ := (small_basics hs hs').1
  have hloss := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn (add_nonneg h₀.le (mul_nonneg hc.le h.middle))) hfee.le
  apply lt_of_le_of_lt (angular_le hs hs' false h)
  apply lt_of_le_of_lt (b := (1-10*a)*(lowLoss s 0 (smallN s)+tilt s false*y) +
    10*a*(lowLoss s (1/10) (smallN s)+tilt s false*y))
  · unfold lowLoss ceiling envelope
    linarith only [hloss,intercept_secant hs hs' false h.middle h.small]
  rcases h.middle.eq_or_lt with he|he
  · rw [← he];simpa
  linarith only [mul_le_mul_of_nonneg_left hl.le (show 0 ≤ 1-10*a by linarith only [h.small]),
    mul_lt_mul_of_pos_left hr (show 0 < 10*a by positivity)]

def lowGap (s : ℕ) (a n y : ℝ) :=
  ratioExp (lowD s) (lowR s) (lowLoss s a n) (tilt s false) y - (1-lowD s+reward s a n y)

private theorem lowGap_n (hs : 3 ≤ s) (hs' : s ≤ 6) (hn : 0 ≤ n) (hn' : n ≤ smallN s)
    (a y : ℝ) (h₀ : lowGap s a 0 y < 0) (h₁ : lowGap s a (smallN s) y < 0) :
    lowGap s a n y < 0 := by
  let N := smallN s
  let P := smallThird s false
  let J := smallJoint s
  have hN := (small_basics hs hs').1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp : 0 ≤ P.D := by change 0 ≤ 3*(smallW s false).γ^2*(unit s^2)^2;positivity
  have hj : 0 ≤ J.D := by change 0 ≤ 3*(smallW s true).γ^2*(unit s^2)^2;positivity
  obtain ⟨_,hb,hc,_⟩ := low_checks hs hs'
  have hd := divisor_pos hs hs' false
  have he : lowGap s a n y ≤ max (lowGap s a 0 y) (lowGap s a N y) := by
    apply endpoints (f := fun n => lowGap s a n y) hn hn'
    have hx : 0 ≤ (lowB s / divisor s false * (P.D * P.T^2) + lowCost s * (J.D * J.T^2))
        *N*n*(N-n) := by
      have hh : 0 < N := hN
      have hu : 0 ≤ N-n := sub_nonneg.mpr hn'
      positivity
    unfold N P J at hx
    unfold lowGap ratioExp reward Box.val lowLoss envelope
    linear_combination hx
  exact he.trans_lt (max_lt h₀ h₁)

theorem mid_compare (hs : 3 ≤ s) (hs' : s ≤ 6) (h : Initial s a y n L)
    (hn : n ≤ smallN s) (hy : 1/4 ≤ y) (hy' : y ≤ 72/100) :
    lowGap s a n y < 0 := by
  obtain ⟨_,hb,hc,_,h₁,h₂,h₃,h₄⟩ := low_checks hs hs'
  have hn₀ := lowGap_n hs hs' h.neg hn 0 y
    (sub_neg.mpr (corner_gap hs hs' h₁ hy hy')) (sub_neg.mpr (corner_gap hs hs' h₂ hy hy'))
  have hn₁ := lowGap_n hs hs' h.neg hn (1/10) y
    (sub_neg.mpr (corner_gap hs hs' h₃ hy hy')) (sub_neg.mpr (corner_gap hs hs' h₄ hy hy'))
  have ht : 0 ≤ (smallThird s false).E := (small_checks hs hs' false).1.1.le
  have hj : (smallJoint s).E = 0 := rfl
  have hh : lowGap s a n y ≤ max (lowGap s 0 n y) (lowGap s (1/10) n y) := by
    apply endpoints (f := fun a => lowGap s a n y) h.middle h.small
    have hd := divisor_pos hs hs' false
    have ha := h.middle
    have ha' := sub_nonneg.mpr h.small
    have he : 0 ≤ lowB s / divisor s false * (smallThird s false).E*a*(1/10-a) := by positivity
    have hi := mul_le_mul_of_nonneg_left (intercept_secant hs hs' false ha h.small)
      (show 0 ≤ exp (y-lowD s)/(lowR s+y)^2 by positivity)
    unfold lowGap ratioExp reward Box.val lowLoss envelope
    rw [hj]
    linear_combination 1/10*hi + 1/10*he
  exact hh.trans_lt (max_lt hn₀ hn₁)

theorem reward_log (hs : 3 ≤ s) (hs' : s ≤ 6) {V : Edge} {w : Weights}
    (hw : ∀ i ∈ V, |w i| ≤ 1) (hv : variance (p s) V w = y) (hn : negative (p s) V w = n)
    (hj : 0 ≤ (smallJoint s).val a y n)
    (h₃ : divisor s false*(y-n-third (p s) V w) ≤ (smallThird s false).val a y n) :
    reward s a n y ≤ y-log (denom (p s) V w) := by
  have hg := (probs hs).1
  have hg' : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have ht := log_den_cube hg.le hg' (by norm_num : (2:ℝ)/3 ≤ 4/5) (by norm_num) hw
  rw [hn,hv] at ht
  obtain ⟨_,hb,hc,_⟩ := low_checks hs hs'
  have hd := divisor_pos hs hs' false
  have hl := mul_le_mul_of_nonneg_left h₃ (div_pos hb hd).le
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne'] at hl
  unfold reward lowB lowA at *
  linarith only [ht,hl,mul_nonneg hc.le hj]

theorem small_low (hs : 3 ≤ s) (hs' : s ≤ 6) (h : Initial s a y n L)
    (hn : n ≤ smallN s) (hy : y ≤ 72/100) {V : Edge} {w : Weights}
    (hw : ∀ i ∈ V, |w i| ≤ 1) (hv : variance (p s) V w = y) (hneg : negative (p s) V w = n)
    (hj : 0 ≤ (smallJoint s).val a y n)
    (h₃ : divisor s false*(y-n-third (p s) V w) ≤ (smallThird s false).val a y n)
    (hupper : moment (p (s+1)) (p s) V w (lowR s) ≤ angular s (angle s false) a L y) : False := by
  obtain ⟨hp,hp',he,hg,hg'⟩ := conditional_bias hs
  have hr := (low_checks hs hs').1
  rcases le_total y (1/4) with h₀|h₀
  · have hl := floor_exp hp.le hp'.le he hg.le hg' hw hr.le
    rw [hv] at hl
    exact (tiny hs hs' h hn h₀).not_ge (hl.trans hupper)
  have hs'₀ := sub_neg.mp (mid_compare hs hs' h hn h₀ hy)
  have hxy : 0 < lowR s + y := add_pos hr (by linarith)
  rw [ratioExp,div_lt_iff₀ (sq_pos_of_pos hxy)] at hs'₀
  have hu := hupper.trans (angular_le hs hs' false h)
  have hu' : moment (p (s+1)) (p s) V w (lowR s) ≤ lowLoss s a n + tilt s false*y := by
    unfold lowLoss ceiling at *
    linarith only [hu]
  let D := denom (p s) V w
  have hd : 0 < D := denom_pos hg.le _ _
  have hx : 1-lowD s+reward s a n y ≤ exp (y-lowD s)/D := by
    rw [← exp_log hd,← exp_sub]
    exact le_trans (by unfold D; linarith only [reward_log hs hs' hw hv hneg hj h₃])
      (add_one_le_exp _)
  have hl := product_floor hp.le hp'.le he hg.le hg' hw hr.le
  rw [hv] at hl
  have hl' : (lowR s + y)^2 ≤ D * (lowLoss s a n + tilt s false*y) :=
    hl.trans (mul_le_mul_of_nonneg_left hu' hd.le)
  have hm := mul_le_mul_of_nonneg_left hl' (div_pos (exp_pos (y-lowD s)) hd).le
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne'] at hm
  linarith only [hs'₀,hm,mul_le_mul_of_nonneg_right hx (sq_nonneg (lowR s+y))]

end
end FixT.Trunc
