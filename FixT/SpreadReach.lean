module

public import FixT.Spread

/-! The three lower estimates on the clipped increment. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube FixT.Trunc
namespace FixT.Trunc.Many
noncomputable section

theorem lift_cap {V : Edge} {w : Weights} {g d : ℝ} (hg : 0 ≤ g)
    (hd : 0 ≤ d) (hd' : d ≤ hi) (hw : ∀ i ∈ V, w i ≤ 1/(1+d)) :
    hi*negative g V w+d*(variance g V w-negative g V w) ≤ lift g hi V w := by
  have heq : hi*negative g V w+d*(variance g V w-negative g V w) =
      ∑ i ∈ V, (hi*g*(min (w i) 0)^2 + d*g*(w i^2-(min (w i) 0)^2)) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,variance,negative]
    ring
  rw [heq]
  apply sum_le_sum
  intro i hi'
  unfold increment capped
  rcases le_total (w i) 0 with h|h
  · rw [min_eq_left h,min_eq_right (by unfold hi; linarith : (1+hi)*w i ≤ 1)]; exact le_of_eq (by ring)
  rw [min_eq_right h]
  rcases le_total 1 ((1+hi)*w i) with hl|hl
  · rw [min_eq_left hl]
    have h₁ := (le_div_iff₀ (by positivity : 0 < 1+d)).mp (hw i hi')
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hg h)]
  rw [min_eq_right hl]
  linarith only [mul_nonneg (sub_nonneg.mpr hd') (mul_nonneg hg (sq_nonneg (w i)))]

end
end FixT.Trunc.Many

namespace FixT.Chain.Heads
noncomputable section
variable {s : ℕ} {b : Chain s} (H : b.Heads)

include H in
theorem reach (hs : 7 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4)
    (he : b.MergeSmall) (hn : b.ν ≤ negMax (p s)) :
    Many.Reach (p s) b.y b.ν (b.raised Many.hi) := by
  have hs' : 3 ≤ s := by omega
  have hn₀ := (b.initial hs' hu ha).neg
  have hn' := hn.trans (many_min hs).2.1
  have hd : 0 ≤ 105/100*b.ν := by positivity
  have hcap := b.pos_norm_large hs hu ha hm he
  rw [min_eq_left hn] at hcap
  constructor
  · obtain ⟨D,hD,h⟩ := b.adapted_cap hs' ha hd hcap
    have hν := b.ν_limit hs'
    have hy := (hν.const_mul Many.hi).add (hD.mul ((b.y_limit hs').sub hν))
    have hz := (b.bump_limit hs' hu ha hm (by norm_num [Many.hi] : 0 ≤ Many.hi)).1
    have hl := le_of_tendsto_of_tendsto hy hz (by
      filter_upwards [h] with n hn
      exact Many.lift_cap (probs hs').1.le hn.1 (hn.2.1.trans (by unfold Many.hi;linarith)) hn.2.2)
    linarith only [hl]
  · have hW : 1/(1+Many.hi) ≤ Many.radius b.ν := by
      apply one_div_le_one_div_of_le (by positivity)
      unfold Many.hi
      linarith
    have hW' : Many.radius b.ν ≤ 1 := (div_le_one (by positivity : 0 < 1+105/100*b.ν)).mpr
      (by linarith)
    have ht := H.threshold_gap hs' hu ha hm (by norm_num [Many.hi] : 0 < Many.hi)
      (by norm_num [Many.hi]) (by norm_num [Many.hi]) hW hW' hcap
    unfold Spread.thresholdGap at ht
    rw [show 1/(1+Many.hi) = 20/29 by norm_num [Many.hi]] at ht
    linarith only [ht]
  intro hg
  have hs₁ : 10 ≤ s := by
    have he := (one_div_le_one_div (Nat.cast_pos.mpr (by omega : 0 < s)) (by norm_num : (0:ℝ)<10)).mp hg
    exact_mod_cast he
  linarith only [H.tail_gain hs₁ hu ha hm hd hcap]

end
end FixT.Chain.Heads
