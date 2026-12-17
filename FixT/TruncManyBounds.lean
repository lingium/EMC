module

public import FixT.TruncManyWeighted

/-! Elementary parameter bounds for all s ≥ 7. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section
variable {s : ℕ} {g : ℝ}

def oddsTop (g : ℝ) := 172/100-135/100*g

theorem many_odds (hs : 7 ≤ s) : 0 < odds s ∧ odds s ≤ oddsTop (p s) :=
  ⟨odds_pos (by omega), (LogComparison.simple_ranges (by omega : 4 ≤ s)).2.2.1.le⟩

theorem many_rho (hs : 7 ≤ s) :
    p s / 2 - p s^2 / 6 ≤ rho s ∧ rho s ≤ p s/2 := by
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨hl,hr⟩ := LogComparison.rho_bounds (by omega : 4 ≤ s)
  exact ⟨by linarith only [hl,pow_nonneg hg.le 3],
    by linarith only [hr,mul_le_mul_of_nonneg_left hu (sq_nonneg (p s)),sq_nonneg (p s)]⟩

theorem many_rho₀ (hs : 7 ≤ s) :
    43/100*p s ≤ p s/2 - 24/100*p s^2 ∧
      p s/2 - 24/100*p s^2 ≤ (1-p s^2)*rho s := by
  obtain ⟨hg,hu⟩ := g_range hs
  have hh := mul_le_mul_of_nonneg_left hu hg.le
  have h₂ := pow_le_pow_left₀ hg.le hu 2
  have hr := (many_rho hs).1
  constructor
  · linarith only [hg,hh]
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-p s^2 by linarith),
    mul_le_mul_of_nonneg_left hu (sq_nonneg (p s)),pow_nonneg hg.le 4,sq_nonneg (p s)]

theorem many_unit (hs : 7 ≤ s) :
    99/100 < unit s ∧ unit s ≤ 1 ∧ 1-p s^2 ≤ unit s^2 := by
  obtain ⟨hg,hu⟩ := g_range hs
  have hh := mul_le_mul_of_nonneg_left hu hg.le
  have h₂ := pow_le_pow_left₀ hg.le hu 2
  obtain ⟨hl,hr⟩ := many_rho hs
  have hp : 0 ≤ rho s := by linarith
  have h₃ := mul_le_mul_of_nonneg_left hr hg.le
  unfold unit
  refine ⟨by linarith,by linarith [mul_nonneg hg.le hp],?_⟩
  linarith only [h₃,sq_nonneg (p s),sq_nonneg (p s*rho s)]

theorem many_min (hs : 7 ≤ s) :
    0 < negMin (p s) ∧ negMax (p s) ≤ 1/4 ∧ negMin (p s) ≤ unit s^2 * negMax (p s) := by
  obtain ⟨hg,hu⟩ := g_range hs
  have h₂ := pow_le_pow_left₀ hg.le hu 2
  have hh := (many_unit hs).2.2
  unfold negMin negMax
  refine ⟨by linarith,by linarith,?_⟩
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1/4-37/100*p s by linarith)
  have hf : 0 ≤ 3/100-1/4*p s+37/100*p s^2 := by
    have hq := sq_nonneg (p s-1/7)
    linarith only [hu,hq]
  linarith only [he,mul_nonneg hg.le hf]

theorem many_chi (hs : 7 ≤ s) : chiMax s = p s/4 := by
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨hc,hC⟩ := many_odds hs
  have h₁ : p s * odds s ≤ (1+p s)/4 := by
    have h := mul_le_mul_of_nonneg_left hC hg.le
    unfold oddsTop at h
    nlinarith
  have he := (conditional_bias (by omega : 3 ≤ s)).2.2.1
  have hp := (conditional_bias (by omega : 3 ≤ s)).1
  apply max_eq_right
  linarith only [he,mul_le_mul_of_nonneg_left h₁ hp.le]

theorem many_coefficients (hs : 7 ≤ s) :
    0 ≤ coeff₀ s ∧ coeff₀ s ≤ p s/4 ∧ 0 ≤ coeff₁ s ∧ coeff₁ s ≤ oddsTop (p s) := by
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨hc,hC⟩ := many_odds hs
  have h₀ : 0 ≤ 1-p s^2 := by nlinarith
  unfold coeff₀ coeff₁
  rw [many_chi hs]
  refine ⟨by positivity,by linarith only [pow_nonneg hg.le 3],by positivity,le_trans ?_ hC⟩
  rw [div_le_iff₀ (by positivity)]
  have h₁ := pow_le_one₀ h₀ (sub_le_self _ (sq_nonneg _)) (n := 2)
  linarith only [mul_le_mul_of_nonneg_right h₁ hc.le, mul_nonneg (sq_nonneg (odds s)) (sq_nonneg (p s))]

theorem penalty_bound (hs : 7 ≤ s) : shiftPenalty (p s) (odds s) 1 ≤ 38/100*p s^2 := by
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨hc,hC⟩ := many_odds hs
  unfold oddsTop at hC
  have hm : 0 < 1-p s/(4*1) := by linarith
  have hab : |odds s-(1+p s)/2| ≤ 122/100 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := sq_le_sq.mpr (hab.trans (le_abs_self _))
  rw [shiftPenalty,div_le_iff₀ (by positivity)]
  have h : (odds s-(1+p s)/2)^2 ≤ 38/100*(4*(1+p s)*(1-p s/(4*1))) := by
    nlinarith only [hh,hg,hu,mul_le_mul_of_nonneg_left hu hg.le]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (p s))]

end
end FixT.Trunc
