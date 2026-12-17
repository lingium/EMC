module

public import FixT.TruncManyRows

/-! The single weighted row for all s ≥ 7, including both geometry tests
and all six vertices of the variance triangle. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section

variable {s : ℕ} {a v n : ℝ}

theorem g_range (hs : 7 ≤ s) : 0 < p s ∧ p s ≤ 1/7 :=
  ⟨(probs (by omega : 3 ≤ s)).1,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)⟩

theorem many_E (hs : 7 ≤ s) : 0 < (manyW s).E := by
  obtain ⟨hg,hg'⟩ := g_range hs
  have hh : 0 < rho s := by
    have hh := (LogComparison.rho_bounds (by omega : 4 ≤ s)).1
    linarith only [hh,hg,mul_le_mul_of_nonneg_left hg' hg.le,pow_nonneg hg.le 3]
  have hp : 0 < 1-(p s)^2*(1-p s)-(p s)^5 := by
    have h₂ := pow_le_pow_left₀ hg.le hg' 2
    have h₅ := pow_le_pow_left₀ hg.le hg' 5
    linarith only [h₂,h₅,pow_nonneg hg.le 3]
  rw [Weighted.E,Weighted.eps]
  change 0 < rho s ^2 - p s*(1-p s)*rho s*(p s*rho s) - p s^3*(p s*rho s)^2
  linarith only [mul_pos hp (sq_pos_of_pos hh)]

theorem many_tests {W : Weighted} (hd : W.checks) (hγ : 0 < W.γ) :
    W.geometry ∧ W.M ≤ 11/1000 := by
  obtain ⟨hr,hr',hb,hb',h₁,h₀,_,_,_,_,_,hm⟩ := hd
  refine ⟨⟨⟨by norm_num, hr,hγ,by norm_num,by norm_num,?_,?_⟩,
    ⟨by norm_num,hr',hγ,by norm_num,by norm_num,?_,?_⟩⟩,?_⟩
  · field_simp
    linarith only [hb']
  · have hh : 0 < W.R₀^2 := sq_pos_of_pos hr
    field_simp
    linarith only [h₀]
  · linarith only [hb]
  · linarith only [h₁]
  · rw [Weighted.M,div_le_iff₀ hr]
    exact (sub_pos.mp hm).le

theorem many_valid (hs : 7 ≤ s) : (manyW s).params.Valid := by
  have hs' : 3 ≤ s := by omega
  have hg := (LogComparison.group_pos hs').1
  have hc : 1-x s = (1+odds s)⁻¹ := by
    have := c_pos hs'
    rw [← one_div,eq_div_iff hg.ne',odds]
    field_simp
    ring
  exact (manyW s).valid hc hg (many_tests (many_geometry hs)
    (show 0 < (manyW s).γ from (by change (0:ℝ) < 17/100;norm_num))).1

theorem triangle_checks {W : Weighted} (h : W.corners a) :
    W.largeBox.corners a (negMin W.g) (11/10) (negMin W.g) 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold Weighted.largeBox Box.corners
  simp only [Weighted.box_val]
  exact ⟨neg_pos.mp h₁,neg_pos.mp h₁,neg_pos.mp h₂,neg_pos.mp h₃⟩

theorem large_negative (hs : 7 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hv : v ≤ 11/10) (hn : n ≤ v)
    (h : negMin (p s) ≤ n → let W := manyW s
      0 ≤ W.expectation a (v/(1-a)) (n/(1-a))
        (W.p₀+(-4/25)*a) (W.n₀+W.n₁*a)) :
    n < negMin (p s) := by
  by_contra! hx
  let W := manyW s
  have h₁ := triangle_checks (corners_zero hs)
  have h₂ := triangle_checks (corners_tenth hs)
  have hE : 0 ≤ W.largeBox.E := (many_E hs).le
  have hD : 0 ≤ W.largeBox.D := by change 0 ≤ 3*W.γ^2; positivity
  have hM := (many_tests (many_geometry hs) (by change (0:ℝ) < 17/100; norm_num)).2
  have hn₀ : 0 ≤ n := by unfold negMin at hx;linarith [(g_range hs).2]
  have hB : 0 ≤ W.largeBox.val a v n :=
    W.box_lower ha (by linarith) hn₀ hn le_rfl le_rfl hM (h hx)
  exact W.largeBox.exclude hE hD ha ha' (hx.trans hn) hv hx hn h₁ h₂ hB

theorem many_rate (hs : 7 ≤ s) :
    let g := p s
    let Δ := g^2*(1+g)/(16*(1-8/9))
    RateCriteria (ridge g) (Δ/(1-x s)) Δ (p (s+1)) (8/9) (1/6) := by
  obtain ⟨hg,hg'⟩ := g_range hs
  have hp : p (s+1) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 8 ≤ s+1 by omega))
  have hu : ridge (p s) ≤ 107/100 := by unfold ridge;nlinarith
  have hx : 36/100 ≤ 1-x s := by
    have hc := (LogComparison.simple_ranges (by omega : 4 ≤ s)).2.2.1
    have hh := c_pos (by omega : 3 ≤ s)
    have he : (1-x s)*(1+odds s) = 1 := by rw [odds];field_simp;ring
    linarith only [mul_le_mul_of_nonneg_left (show 1+odds s ≤ 272/100 by linarith) hh.le,he]
  have hd : p s^2*(1+p s)/(16*(1-8/9)) ≤ 14/1000 := by
    have h₂ := pow_le_pow_left₀ hg.le hg' 2
    rw [div_le_iff₀ (by norm_num)]
    linarith only [mul_le_mul h₂ (add_le_add le_rfl hg') (by positivity : 0 ≤ 1+p s) (by positivity)]
  dsimp only
  constructor
  · have h : p s^2*(1+p s)/(16*(1-8/9))/(1-x s) ≤ 4/100 := by
      rw [div_le_iff₀ (by linarith : 0 < 1-x s)]
      exact hd.trans (by linarith)
    linarith
  · linarith
  · linarith only [hd,mul_le_mul
      (show 1/6-107/100/10 ≤ 1/6-ridge (p s)/10 by linarith)
      (show 1/6-1/8*(8/9) ≤ 1/6-p (s+1)*(8/9) by linarith)
      (by norm_num) (by linarith)]

end
end FixT.Trunc
