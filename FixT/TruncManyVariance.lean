module

public import FixT.TruncManyBounds

/-! The rough and refined variance bounds when s ≥ 7. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section

variable {a g y n L : ℝ} {s : ℕ}

def roughMargin (g a : ℝ) :=
  (1+2*g-(g+a)*oddsTop g-g/4+43/100*g*(1-a))*(11/10) -
    (1+g)*(1-a)+2*(43/100)*g*a*(1-a)-a*(g*(1+g)/4+38/100*g^2)

def fineMargin (g a : ℝ) :=
  let r := g/2-24/100*g^2
  (1+2*g-g*oddsTop g+r*(1-a))*(1025/1000-75/100*a) -
    (1+g+58/100*g^2)*(1-a)-a*(g*(1+g)/4+38/100*g^2-2*r*(1-a))-
    (g/4+oddsTop g*a)*negMax g

theorem rough_positive (hg : 0 ≤ g) (hu : g ≤ 1/7) (ha : 0 ≤ a) (ha' : a ≤ 1/10) :
    0 < roughMargin g a := by
  have hl : 0 < roughMargin g 0 := by
    have h := positiveQuad.eval (a := 1/10) (b := -247/500) (c := 297/200)
      (by norm_num [positiveQuad]) hg hu
    unfold roughMargin oddsTop
    linarith only [h]
  have hr : 0 < roughMargin g (1/10) := by
    have h := positiveQuad.eval (a := 27/2500) (b := -601/2500) (c := 711/500)
      (by norm_num [positiveQuad]) hg hu
    unfold roughMargin oddsTop
    linarith only [h]
  have hm := endpoints (f := fun a => -roughMargin g a) ha ha' (by
    unfold roughMargin
    linarith only [mul_nonneg (mul_nonneg hg ha) (sub_nonneg.mpr ha')])
  exact neg_neg_iff_pos.mp (hm.trans_lt (max_lt (neg_neg_of_pos hl) (neg_neg_of_pos hr)))

theorem fine_positive (hg : 0 ≤ g) (hu : g ≤ 1/7) (ha : 0 ≤ a) (ha' : a ≤ 1/10) :
    0 < fineMargin g a := by
  have hl : 0 < fineMargin g 0 := by
    have h := positiveQuad.eval (a := 1/40) (b := -263/1000) (c := 2601/4000)
      (by norm_num [positiveQuad]) hg hu
    unfold fineMargin oddsTop negMax
    linarith only [h]
  have hr : 0 < fineMargin g (1/10) := by
    have h := positiveQuad.eval (a := 7/1000) (b := -10661/100000) (c := 9833/20000)
      (by norm_num [positiveQuad]) hg hu
    unfold fineMargin oddsTop negMax
    linarith only [h]
  have hm := endpoints (f := fun a => -fineMargin g a) ha ha' (by
    have hr' : 0 ≤ g/2-24/100*g^2 := by nlinarith
    unfold fineMargin
    linarith only [mul_nonneg (mul_nonneg hr' ha) (sub_nonneg.mpr ha')])
  exact neg_neg_iff_pos.mp (hm.trans_lt (max_lt (neg_neg_of_pos hl) (neg_neg_of_pos hr)))

theorem Initial.many_loss (h : Initial s a y n L) (hs : 7 ≤ s) :
    L ≤ (p s/4+oddsTop (p s)*a)*n := by
  obtain ⟨_,h₁,_,h₂⟩ := many_coefficients hs
  exact h.mixed.trans (mul_le_mul_of_nonneg_right
    (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ h.middle)) h.neg)

theorem Initial.many_rough (h : Initial s a y n L) (hs : 7 ≤ s) :
    unit s^2*y < 11/10 := by
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨hm,hc⟩ := many_odds hs
  have hl := h.middle
  have hh := h.small
  have he : 0 ≤ 1-a := by linarith
  have hρ := (many_rho₀ hs).1.trans (many_rho₀ hs).2
  have hr : 0 ≤ rho s := by nlinarith [(many_rho hs).1]
  have hv := h.neg.trans h.order
  have hb : 0 ≤ oddsTop (p s) := hm.le.trans hc
  have hd : 0 < 1+2*p s-(p s+a)*oddsTop (p s)-p s/4+43/100*p s*(1-a) := by
    have hx : oddsTop (p s) ≤ 172/100 := by unfold oddsTop;linarith
    linarith only [mul_le_mul (add_le_add hu hh) hx hb (by norm_num),hg,mul_nonneg hg.le he]
  have hL := (h.many_loss hs).trans (mul_le_mul_of_nonneg_left h.order (by positivity))
  have hb' := rough_positive hg.le hu hl hh
  have hh' := h.first
  unfold mu firstRhs at hh'
  unfold roughMargin at hb'
  by_contra! hv'
  have hm' := mul_le_mul_of_nonneg_right hv' hd.le
  have he' := mul_le_mul_of_nonneg_right hρ he
  have hq := mul_le_mul_of_nonneg_left hc hg.le
  linarith only [hm',hb',hh',mul_le_mul_of_nonneg_left hL (sq_nonneg (unit s)),
    mul_le_mul_of_nonneg_right he' (mul_nonneg (sq_nonneg (unit s)) hv),
    mul_le_mul_of_nonneg_right hq (mul_nonneg (sq_nonneg (unit s)) hv),
    mul_le_mul_of_nonneg_left (penalty_bound hs) hl,
    mul_le_mul_of_nonneg_left he' hl, mul_nonneg (mul_nonneg
      (show 0 ≤ 1+p s by positivity) (mul_nonneg hg.le hr)) he]

theorem neg_normalized (hs : 7 ≤ s) (hn : unit s^2*n < negMin (p s)) : n < negMax (p s) := by
  have hp : 0 < unit s := by linarith [(many_unit hs).1]
  exact lt_of_mul_lt_mul_left (hn.trans_le (many_min hs).2.2) (sq_nonneg _)

private theorem principal (hs : 7 ≤ s) :
    (1+p s)*(1-p s*rho s) ≤ (unit s)^2 * (1+p s+58/100*p s^2) := by
  obtain ⟨hg,hu⟩ := g_range hs
  have hp : 0 ≤ rho s := by nlinarith [(many_rho hs).1]
  have h₁ : 0 ≤ 1-p s*rho s := by nlinarith [(many_rho hs).2]
  have h₂ : (1+p s) ≤ (1-p s*rho s)*(1+p s+58/100*p s^2) := by
    have hc : 0 ≤ 58/100 - (1+p s+58/100*p s^2)/2 := by
      nlinarith [pow_le_pow_left₀ hg.le hu 2]
    linarith only [mul_nonneg hc (sq_nonneg (p s)),
      mul_le_mul_of_nonneg_left (many_rho hs).2
        (by positivity : 0 ≤ p s*(1+p s+58/100*p s^2))]
  have h₃ := pow_le_pow_left₀ h₁ (show 1-p s*rho s ≤ unit s by
    unfold unit; linarith only [mul_nonneg hg.le hp]) 2
  linarith only [mul_le_mul_of_nonneg_right h₂ h₁,
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 1+p s+58/100*p s^2)]

theorem Initial.many_fine (h : Initial s a y n L) (hs : 7 ≤ s) (hn : n ≤ negMax (p s)) :
    y ≤ 1025/1000 - 75/100*a := by
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨hm,hc⟩ := many_odds hs
  obtain ⟨hU,hU',_⟩ := many_unit hs
  let r := p s/2-24/100*p s^2
  let B := oddsTop (p s)
  let J := p s*(1+p s)/4+38/100*p s^2-2*r*(1-a)
  have hr : 0 ≤ r := by unfold r; nlinarith
  have hB : 0 < B := hm.trans_le hc
  have hB' : B ≤ 172/100 := by unfold B oddsTop;linarith
  have ha := h.middle
  have ha' := h.small
  have he : 0 ≤ 1-a := by linarith
  have hv := h.neg.trans h.order
  have hh := (many_rho₀ hs).2
  have hJ : J ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_left (show 9/10 ≤ 1-a by linarith) hr
    unfold J r at *
    linarith only [h₁,mul_le_mul_of_nonneg_left hu hg.le,hg]
  have hu₂ : unit s^2 ≤ 1 := pow_le_one₀ (by linarith) hU'
  have hρ : r ≤ (1-p s^2)*rho s := hh
  have hj : firstRhs s a ≤ unit s^2*((1+p s+58/100*p s^2)*(1-a)+a*J) := by
    have h₁ : p s*(1+p s)/4+shiftPenalty (p s) (odds s) 1 -
        2*(1-p s^2)*rho s*(1-a) ≤ J := by
      unfold J
      linarith only [penalty_bound hs,mul_le_mul_of_nonneg_right hρ he]
    have h₂ : J ≤ unit s^2 * J := by linarith only [mul_le_mul_of_nonpos_right hu₂ hJ]
    unfold firstRhs
    linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₂) ha,
      mul_le_mul_of_nonneg_right (principal hs) he]
  have hL := (h.many_loss hs).trans
    (mul_le_mul_of_nonneg_left hn (by change 0 ≤ p s/4+B*a; positivity))
  have hA : 0 < 1+2*p s-p s*B+r*(1-a) := by
    linarith only [mul_le_mul_of_nonneg_left hB' hg.le,hg,mul_nonneg hr he]
  have hweak : (1+2*p s-p s*B+r*(1-a))*y ≤
      (1+p s+58/100*p s^2)*(1-a)+a*J+(p s/4+B*a)*negMax (p s) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < unit s by linarith))
    have hc' : 1+2*p s-p s*B+r*(1-a) ≤ mu s-a*(1-p s^2)*rho s := by
      unfold mu B
      linarith only [mul_le_mul_of_nonneg_left hc hg.le,mul_le_mul_of_nonneg_right hρ he]
    unfold B
    unfold B at hc'
    linarith only [h.first,hj,mul_le_mul_of_nonneg_left hL (sq_nonneg (unit s)),
      mul_le_mul_of_nonneg_right hc' (mul_nonneg (sq_nonneg (unit s)) hv)]
  apply le_of_mul_le_mul_left _ hA
  have hmargin := fine_positive hg.le hu ha ha'
  unfold fineMargin at hmargin
  unfold J B r at *
  linarith only [hweak,hmargin]

end
end FixT.Trunc
