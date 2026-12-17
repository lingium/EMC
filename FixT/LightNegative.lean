module

public import FixT.LightPrice

/-! Maximizing the negative-coordinate contribution over both endpoint
sizes and all admissible jump proportions. -/

@[expose] public section
namespace FixT.Light
noncomputable section
open Data
variable {s : ℕ} {a m r : ℝ}

def gain (s : ℕ) (m r : ℝ) :=
  let W := input s
  (1-r)*(W.d*m+p (s+1)*W.g*W.C)+W.g*r*(1-W.Q*r*m)/4

def upper (s : ℕ) (m r : ℝ) :=
  let W := input s
  W.kN-W.N*m+W.lam*W.d*gain s m r

def r₀ (s : ℕ) := (input s).bx/(input s).probe

theorem ratio_data (hs : 3 ≤ s) :
    let W := input s
    0 < W.b ∧ 0 < W.x ∧ 0 < W.probe ∧ 0 ≤ r₀ s ∧ r₀ s ≤ 1 := by
  let W := input s
  have h := good hs
  have hg : 0 < W.g := h.g_pos
  have hc : 0 < W.C := h.C_pos
  have hb : 0 < W.b := (LogComparison.group_pos hs).2
  have hx : W.x = FixT.x (s+1) := by simp [W,input,Data.x,baseMass,FixT.x]
  have hx' : 0 < W.x := by rw [hx]; linarith [(phase_bounds (show 3 ≤ s+1 by omega)).1]
  have hp : 0 < W.probe := by unfold probe; positivity
  refine ⟨hb,hx',hp,?_,?_⟩
  · exact div_nonneg (mul_nonneg hg.le hx'.le) hp.le
  · exact (div_le_one hp).mpr (le_add_of_nonneg_left (mul_pos hb hc).le)

theorem zero_cost (hs : 3 ≤ s) (hr : 0 ≤ r) (hu : r ≤ 1) :
    upper s 0 r < (input s).price (1/10) := by
  let W := input s
  have h := good hs
  have hg := h.g_pos
  have hd : 0 ≤ W.d := sub_nonneg.mpr (pow_le_one₀ h.g_pos.le (by linarith [h.g_le]))
  have hl : gain s 0 r ≤ W.χ := by
    have h₁ := (le_max_left ..).trans (chi_bound hs)
    have h₂ := (le_max_right ..).trans (chi_bound hs)
    unfold gain
    dsimp only [W,input] at *
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h₂ hr]
  have hh := h.pr.2.2.1
  change 0 < W.price (1/10)-W.kN-W.lam*W.d*W.χ at hh
  change W.kN-W.N*0+W.lam*W.d*gain s 0 r < W.price (1/10)
  linarith only [hh,mul_le_mul_of_nonneg_left hl (mul_nonneg h.lam_pos.le hd)]

theorem threshold_cost (hs : 3 ≤ s) :
    upper s (1/4) (r₀ s) < (input s).price (1/10) := by
  let W := input s
  have h := good hs
  have hq : 0 < W.Q := add_pos zero_lt_one h.g_pos
  have hp : 0 < W.probe := (ratio_data hs).2.2.1
  have he : W.Q*p (s+1) = W.g := p_mul hs
  have hd : r₀ s * W.probe = W.bx := div_mul_cancel₀ _ hp.ne'
  have hh := h.pr.2.2.2
  have hn : gain s (1/4) (r₀ s)*W.probe^2*W.Q =
      (W.probe-W.bx)*W.probe*(W.Q*W.d/4+W.g^2*W.C) +
      W.Q*W.g*W.bx*(W.probe-W.Q*W.bx/4)/4 := by
    rw [← hd]
    change ((1-r₀ s)*(W.d*(1/4)+p (s+1)*W.g*W.C)+W.g*r₀ s*(1-W.Q*r₀ s*(1/4))/4) *
      W.probe^2*W.Q = _
    linear_combination (1-r₀ s)*W.probe^2*W.g*W.C*he
  apply (mul_lt_mul_iff_left₀ (mul_pos (sq_pos_of_pos hp) hq)).mp
  change (W.kN-W.N*(1/4)+W.lam*W.d*gain s (1/4) (r₀ s))*_ < W.price (1/10)*_
  change 0 < (W.price (1/10)+W.N/4-W.kN)*W.probe^2*W.Q-W.lam*W.d* _ at hh
  dsimp only [W] at *
  linarith only [hh,congrArg (fun v => (input s).lam*(input s).d*v) hn]

theorem quarter_cost (hs : 3 ≤ s) (hr : r₀ s ≤ r) :
    upper s (1/4) r ≤ (input s).price (1/10) := by
  have h := good hs
  have hp := h.g_pos
  have hg := h.g_le
  have hq : 0 < (input s).Q := add_pos zero_lt_one hp
  have hd : 0 ≤ (input s).d := by unfold d; nlinarith
  apply le_trans _ (threshold_cost hs).le
  dsimp only [upper]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.lam_pos.le hd)
  have h₀ := (ratio_data hs).2.2.2.1
  have h₁ : (input s).g/4 ≤ (input s).d/4+p (s+1)*(input s).g*(input s).C := by
    have hpos := mul_pos (mul_pos (probs (show 3 ≤ s+1 by omega)).1 hp) h.C_pos
    unfold d; nlinarith
  have he := pow_le_pow_left₀ h₀ hr 2
  dsimp only [gain]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left he (mul_pos hp hq).le]

theorem negative_bound (hs : 3 ≤ s) (hm : 0 ≤ m) (hm' : m ≤ 1/4)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hcond : 0 < m → r₀ s ≤ r) (ha : 1/10 ≤ a) :
    (input s).basic (-m)+(input s).lam*(input s).d*gain s m r ≤ (input s).price a := by
  have h := good hs
  have hpos : 0 ≤ (input s).ε := by
    change 0 ≤ p s*(p s*(rho s/p s))
    have := (probs hs).1
    have := rho_pos hs
    positivity
  have hp : (input s).price (1/10) ≤ (input s).price a := by
    unfold price
    linarith only [mul_nonneg (mul_nonneg h.pr.1.le hpos) (sub_nonneg.mpr ha)]
  apply le_trans (add_le_add (basic_negative hs hm hm') le_rfl)
  apply le_trans _ hp
  have h₀ := (zero_cost hs hr hr').le
  rcases hm.eq_or_lt with he | he
  · subst m; exact h₀
  have h₁ := quarter_cost hs (hcond he)
  dsimp only [upper,gain] at h₀ h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hm'),mul_le_mul_of_nonneg_right h₁ hm]

end
end FixT.Light
