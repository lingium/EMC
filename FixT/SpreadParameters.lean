module

public import FixT.SpreadRank

/-! Constants for the lower bound on spread in the long matching range. -/

@[expose] public section
open Finset LargeKT FixT.Trunc
namespace FixT.Spread
noncomputable section

def level (s : ℕ) := (1-rho s)/(1-p s)
def cost (s : ℕ) := level s / x (s+1)
def factor (s : ℕ) := 1 + p s * cost s

variable {s : ℕ}

theorem small_bias (hs : 10 ≤ s) : 0 < p s ∧ p s ≤ 1/10 :=
  ⟨(probs (by omega : 3 ≤ s)).1,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)⟩

theorem level_id (hs : 3 ≤ s) :
    (1-p s)^s * (1+p s*level s) = baseMass s := by
  have hp : 0 < 1-p s := by linarith [(probs hs).2.1,(probs hs).2.2]
  have hu : 0 < p s := (probs hs).1
  have h₁ := (LogComparison.parameter_identities hs).1
  have h₂ : (1-p s)^(s-1)*(1+odds s) = 1 := by rw [h₁,mul_inv_cancel₀ (by positivity)]
  have h₃ : (1-p s)^s = (1-p s)^(s-1)*(1-p s) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [h₃,level,rho,mul_assoc, mul_add,mul_one,mul_left_comm (1-p s),mul_div_cancel₀ _ hp.ne',
    mul_sub,mul_div_cancel₀ _ hu.ne']
  linarith only [congrArg (fun y => baseMass s*y) h₂]

theorem factor_id (hs : 3 ≤ s) :
    (1-p s)^s * factor s * x (s+1) = (1-(1-p s)^s)*baseMass s := by
  have hx : 0 < x (s+1) := by linarith only [(phase_bounds (by omega : 3 ≤ s+1)).1]
  rw [factor,cost,mul_assoc,add_mul,mul_assoc (p s),div_mul_cancel₀ _ hx.ne']
  linarith only [level_id hs,congrArg (fun t => (1-p s)^s*t) (mass_id s)]

theorem level_lower (hs : 10 ≤ s) :
    1+p s*(1+p s)/2 ≤ level s := by
  obtain ⟨hg,hu⟩ := small_bias hs
  rw [level,le_div_iff₀ (by linarith : 0 < 1-p s)]
  linarith only [(many_rho (by omega : 7 ≤ s)).2,pow_nonneg hg.le 3]

theorem cost_bounds (hs : 10 ≤ s) : 0 < cost s ∧ cost s ≤ 7/4 := by
  obtain ⟨hg,hu⟩ := small_bias hs
  have hx : 61/100 ≤ x (s+1) := by
    have hm := (LogComparison.parameter_ranges (by omega : 4 ≤ s)).2.2.2
    unfold Bernstein.bhi at hm
    linarith only [hm,hu,mass_id s,sq_nonneg (p s)]
  have hh := level_lower hs
  have hp : 0 < level s := lt_of_lt_of_le (by positivity) hh
  rw [cost,div_le_iff₀ (by linarith : 0 < x (s+1))]
  refine ⟨div_pos hp (by linarith),?_⟩
  rw [level,div_le_iff₀ (by linarith : 0 < 1-p s)]
  linarith only [rho_linear (by omega : 4 ≤ s),hu,
    mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ 1-p s)]

theorem factor_bounds (hs : 10 ≤ s) :
    1 ≤ factor s ∧ factor s ≤ 1175/1000 ∧
      factor s^2 ≤ 1+4*p s ∧ factor s-1 ≤ 7/4*p s := by
  obtain ⟨hg,hu⟩ := small_bias hs
  obtain ⟨hc,hc'⟩ := cost_bounds hs
  have ht : p s * cost s ≤ 7/4*p s := by linarith only [mul_le_mul_of_nonneg_left hc' hg.le]
  unfold factor
  have hp := mul_pos hg hc
  refine ⟨by linarith,by linarith,?_,by linarith⟩
  linarith only [pow_le_pow_left₀ hp.le ht 2,ht,mul_le_mul_of_nonneg_left hu hg.le,hg]

theorem odds_cap (hs : 10 ≤ s) : 0 < odds (s+1) ∧ odds (s+1) ≤ 7/4 := by
  have h := (LogComparison.simple_ranges (by omega : 4 ≤ s+1)).2.2.1
  exact ⟨odds_pos (by omega),by linarith [(probs (by omega : 3 ≤ s+1)).1]⟩

end
end FixT.Spread
