module

public import FixT.TruncLargeLimit
public import FixT.TruncThirdLimit

/-! The two small-range lower bounds and the cost of the clipped tilt. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube FixT.Trunc
namespace FixT.Chain
noncomputable section
variable {s : ℕ} (b : Chain s)

theorem few_low (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s) (ha : b.a < 1/10)
    (hm : b.m < 1/4) : Low s b.a b.y b.ν b.L b.thirdLimit := by
  have hy := b.y_limit hs
  have hn := b.ν_limit hs
  have ht := b.third_limit hs hu ha hm
  have hl := (hy.const_add (lowR s)).pow 2
  obtain ⟨hp,hp',he,hg,hg'⟩ := conditional_bias hs
  have hg₁ : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hr := (low_checks hs hs').1.le
  constructor
  · apply b.few_angular hs hs' hu false _ _ (hl.mul hy.neg.rexp)
    filter_upwards [b.norm_range hs hu ha hm] with n hw
    exact floor_exp hp.le hp'.le he hg.le hg' (fun i hi => (hw i hi).1) hr
  have hu' := (hn.add ((hy.sub hn).const_mul (lowA s))).sub (ht.const_mul (lowB s))
  apply b.few_angular hs hs' hu false _ _ (hl.mul hu'.neg.rexp)
  filter_upwards [b.norm_range hs hu ha hm] with n hw
  have hw' : ∀ i ∈ b.V n, |b.normSlope n i| ≤ 1 := fun i hi => (hw i hi).1
  have he' := Real.exp_le_exp.mpr (log_den_cube hg.le hg₁
    (by norm_num : (2:ℝ)/3 ≤ 4/5) (by norm_num) hw')
  rw [Real.exp_log (denom_pos hg.le _ _)] at he'
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (b.momAt ..)]
  exact (product_floor hp.le hp'.le he hg.le hg' hw' hr).trans
    (mul_le_mul_of_nonneg_right he' (moment_nonneg hp.le hp'.le ..))

theorem small_head (H : b.Heads) (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s)
    (he : b.MergeSmall) (ha : b.a < 1/10) (hm : b.m < 1/4) (hn : b.ν ≤ smallN s) :
    0 ≤ headGap s b.ν ∧ headGap s b.ν ≤ 1-p s-b.y+3*b.raised (1/3) := by
  let W := 1-smallκ s*b.ν
  have hk := (small_basics hs hs').1.2.2.2.2.2.2.2.2.2.2.2.1
  have hx : 0 ≤ smallκ s*b.ν := mul_nonneg hk.le (b.initial hs hu ha).neg
  have h₁ : 1/(1+1/3) ≤ 1-smallκ s*smallN s := by
    interval_cases s <;> norm_num [smallκ,smallN]
  have hW : 1/(1+1/3) ≤ W :=
    h₁.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hn hk.le))
  have hW' : W ≤ 1 := sub_le_self _ hx
  have hcap := b.pos_norm_small hs hs' hu ha hm he
  rw [min_eq_left hn,mul_comm (Trunc.unit s),← div_le_iff₀ (unit_pos hs)] at hcap
  have hT := H.threshold_gap hs hu ha hm (by norm_num : (0:ℝ) < 1/3)
    (by norm_num) (by norm_num) hW hW' hcap
  constructor
  · exact mul_nonneg hx (add_nonneg (sub_nonneg.mpr (conditional_bias hs).2.2.2.2)
      (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/(1+1/3)).trans hW)))
  unfold W Spread.thresholdGap at hT
  unfold headGap
  ring_nf at hT ⊢
  exact hT

theorem few_cubic (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4) :
    b.raised (1/3) ≤ (4/3)*(b.y-b.thirdLimit) := by
  have hv := (b.bump_limit hs hu ha hm (by norm_num : (0:ℝ) ≤ 1/3)).1
  have ht := ((b.y_limit hs).sub (b.third_limit hs hu ha hm)).const_mul (1+1/3)
  rw [show (4:ℝ)/3 = 1+1/3 by norm_num]
  apply le_of_tendsto_of_tendsto hv ht
  filter_upwards [b.norm_range hs hu ha hm] with n hn
  exact lift_cube (probs hs).1.le (by norm_num) (fun i hi => (hn i hi).1)

def costAt (n : ℕ) :=
  charge (p s) (plane s).γ (b.V n) (b.normSlope n) (capped (1/3) (b.normSlope n))

theorem cost_limit (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s) (ha : b.a < 1/10)
    (hm : b.m < 1/4) :
    ∃ τ, Converges b.costAt τ ∧ 0 ≤ τ ∧
      τ ≤ capCost (1/3) (plane s).γ (plane s).a (plane s).b (b.raised (1/3)) (b.y-b.thirdLimit) := by
  let F := plane s
  let c := capCost (1/3) F.γ F.a F.b
  have hg : F.g = p s := (roof_checks hs hs').1
  have hc : F.constants := plane_constants hs hs'
  obtain ⟨hgp,hgu,_,_,_,hgp',hge,_,hb,hA,_⟩ := hc
  have hg₀ := (probs hs).1
  have hglog : Real.log (1+p s) ≤ F.γ*p s := by
    rw [← hg,mul_comm,Real.log_le_iff_le_exp (by positivity)]
    exact hge.trans (exp_lower (by decide) (by linarith)).2
  have hγ := (by positivity : 0 ≤ 1/(1+p s)).trans (gamma_lower hg₀ hglog)
  have hv := (b.bump_limit hs hu ha hm (by norm_num : (0:ℝ) ≤ 1/3)).1
  have ht := (b.y_limit hs).sub (b.third_limit hs hu ha hm)
  have hl : Converges (fun n => c (b.bumpAt (1/3) n) (b.yAt n-b.thirdAt n))
      (c (b.raised (1/3)) (b.y-b.thirdLimit)) := by
    have hf : Continuous (fun x : ℝ × ℝ => c x.1 x.2) := by unfold c capCost;fun_prop
    exact hf.continuousAt.tendsto.comp (hv.prodMk_nhds ht)
  have he : ∀ᶠ n in along, 0 ≤ b.costAt n ∧ b.costAt n ≤
      c (b.bumpAt (1/3) n) (b.yAt n-b.thirdAt n) := by
    filter_upwards [b.norm_range hs hu ha hm] with n hn
    refine ⟨charge_nonneg hg₀.le hγ _ _ _,?_⟩
    unfold c Plane.a Plane.b
    rw [hg]
    exact charge_cube hg₀ (hg ▸ hgu) (by norm_num : (0:ℝ) < 1/3) hglog
      (le_refl (2/3)) (by norm_num)
      (by simpa only [Plane.b,hg] using hb.le)
      (by simpa only [Plane.a,Plane.b,hg] using hA) (fun i hi => (hn i hi).1)
      (cap_abs (fun i hi => (hn i hi).2 _ (by norm_num) (by norm_num)))
  obtain ⟨τ,hτ,hτ'⟩ := bounded_limit (a := 0)
    (b := c (b.raised (1/3)) (b.y-b.thirdLimit)+1) (f := b.costAt)
    ((he.and (hl.eventually_lt_const (by linarith : c (b.raised (1/3)) (b.y-b.thirdLimit) <
      c (b.raised (1/3)) (b.y-b.thirdLimit)+1))).mono fun _ hh => ⟨hh.1.1,hh.1.2.trans hh.2.le⟩)
  exact ⟨τ,hτ',hτ.1,le_of_tendsto_of_tendsto hτ' hl (he.mono fun _ h => h.2)⟩

end
end FixT.Chain
