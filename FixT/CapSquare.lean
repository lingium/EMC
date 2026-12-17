module

public import FixT.RefinedLoss

/-! Upper comparison for the translated square at h = 5/4. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {s : ℕ}

def capB (s : ℕ) (m : ℝ) := x s * capMu (p s) (odds s) m
def capPi (g : ℝ) := g*(1+g)*(5/4)/4 + g*(1-g)/20

theorem cap_penalty (hs : 3 ≤ s) :
    shiftPenalty (p s) (odds s) (5/4) ≤ p s*(1-p s)/20 := by
  have hg := (probs hs).1
  have hu : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hc : odds s ≤ 172/100-135/100*p s := by
    rcases hs.eq_or_lt with h | h
    · subst s; norm_num [odds,p,q,x]
    exact (LogComparison.simple_ranges h).2.2.1.le
  have ht := Bernstein.variance_margin _ hg.le hu
  have hs' : (odds s-(1+p s)/2)^2 ≤ (122/100-185/100*p s)^2 :=
    pow_le_pow_left₀ (by linarith [odds_gt_one hs]) (by linarith) _
  have hp : 0 < 1-p s/(4*(5/4)) := by linarith
  rw [shiftPenalty,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg (p s)),
    mul_le_mul_of_nonneg_left ht.le hg.le,hg]

theorem cap_mu_pos (hs : 3 ≤ s) {m : ℝ} (hm : 1/4 ≤ m) :
    0 < capMu (p s) (odds s) m := by
  have hg := (probs hs).1
  have hu : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hc := odds_pos hs
  have hd : 8/9 ≤ 1-p s^2 := by nlinarith
  have h₁ : p s*(1-p s^2) ≤ 1/3 := by nlinarith [pow_nonneg hg.le 3]
  have h₂ := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/9) hd 2)
    hm (by norm_num) (sq_nonneg _)
  have h₃ := sub_nonneg.mpr (by linarith : p s ≤ 1)
  unfold capMu chi₀
  linarith only [h₁,h₂,show 0 ≤ (1-p s)*p s^2*odds s by positivity]

theorem cap_factor (hs : 3 ≤ s) (m : ℝ) :
    (1+odds s)*capB s m = odds s*capMu (p s) (odds s) m := by
  have hx : 0 < 1-x s := by linarith [(phase_bounds hs).2,(probs hs).1,(probs hs).2.2]
  rw [capB,← mul_assoc,show (1+odds s)*x s = odds s by rw [odds]; field_simp; ring]

def capRight (s : ℕ) (m v a d μ : ℝ) :=
  let g := p s
  let C := odds s
  let Q := 1+g
  let B := capB s m
  let h : ℝ := 5/4
  (1+C)*d*(Q*h^2+B*h+B^2/4) - 2*h*(1/g-g)*μ*a + a*capPi g -
    (2*Q*h-1-g*C-chi₀ g+(1/g-g)*μ)*v

theorem Chain.cap_finite (b : Chain s) (hs : 3 ≤ s) (hu : Upper s) (n : ℕ)
    (hm : 0 ≤ capMu (p s) (odds s) (b.peakAt n)) :
    (b.T n).translated s (b.V n) (5/4+capB s (b.peakAt n)/2) ≤
      capRight s (b.peakAt n) ((b.T n).linearEnergy s (b.V n))
        (prob (s+1) (b.V n) (b.T n).middleRow) (prob (s+1) (b.V n) (b.T n).zero)
        ((b.T n).meanJ s (b.V n)) := by
  have h₁ := shifted_variance hs hu (b.standard n) (by norm_num : (1:ℝ) ≤ 5/4)
  have h₂ := Table.refined_mixed hs hu (b.standard n) (le_refl (b.peakAt n)) hm
  have h₃ := mul_le_mul_of_nonneg_left (cap_penalty hs)
    (prob_bounds (by omega : 3 ≤ s+1) (b.V n) (b.T n).middleRow).1
  have h₄ : 1 ≤ 1+p s - p s*(1+p s)/(4*(5/4))*(1+odds s) := by
    linarith only [mul_le_mul_of_nonneg_left (odds_bound hs) (probs hs).1.le,(probs hs).1]
  have h₅ := mul_le_mul_of_nonneg_right h₄ (b.translated_pos hs n (5/4))
  dsimp only at h₁
  rw [Table.translate,cap_factor hs,capRight]
  dsimp only [capPi]
  linarith only [h₁,h₂,h₃,h₅]

end
end FixT
