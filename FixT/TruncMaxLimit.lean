module

public import FixT.TruncMax

/-! Passing the loss estimate to the maximal positive point. Only points
with unscaled input coefficient at least one half need a merge estimate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Trunc
namespace FixT.Chain
noncomputable section
variable {s : ℕ} (b : Chain s)

theorem negative_limit_bound (hs : 3 ≤ s) :
    0 ≤ b.negEnergy ∧ b.negEnergy ≤ b.v :=
  ⟨ge_of_tendsto (b.neg_limit hs) (Eventually.of_forall fun _ => (b.neg_bounds hs _).1),
    le_of_tendsto_of_tendsto (b.neg_limit hs) (b.v_limit hs)
      (Eventually.of_forall fun _ => (b.neg_bounds hs _).2)⟩

theorem odds_times (hs : 3 ≤ s) : p s * odds (s+1) ≤ 1 := by
  rcases le_or_gt 7 s with h|h
  · have he : odds (s+1) ≤ 2 := by
      linarith only [(LogComparison.simple_ranges (by omega : 4 ≤ s+1)).2.2.1,(probs (by omega : 3 ≤ s+1)).1]
    linarith only [mul_le_mul (g_range h).2 he (odds_pos (by omega : 3 ≤ s+1)).le (by norm_num)]
  interval_cases s <;> norm_num [odds,x,p,q]

theorem scaled_deficit (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10)
    (hm : b.m < 1/4) (he : b.MergeSmall) (hw : 1/2 < b.posMax)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ b.negEnergy) :
    let g := p s
    let h := 35/100+g/2
    let z := 1-h
    deficitLower (1/6) h z g (baseMass s) (x (s+1)) v b.m ≤
      degreeCost (1/6) h z v * ((1-x s)*(Trunc.unit s-b.posMax)) := by
  classical
  let g := p s
  let h := 35/100+g/2
  let z := 1-h
  have hg : 0 < g := (probs hs).1
  have hg' : g ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hh : 0 < h := by unfold h; positivity
  have hz : 0 ≤ z := by unfold z h;linarith
  let r := Real.sqrt (v/b.negEnergy)
  have hn₀ := (b.negative_limit_bound hs).1
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact div_le_one_of_le₀ hv' hn₀⟩
  have hrv : r^2*b.negEnergy = v := by
    unfold r
    rw [Real.sq_sqrt (div_nonneg hv hn₀)]
    rcases hn₀.eq_or_lt with h₀|hp
    · rw [show v=0 by linarith,zero_div,zero_mul]
    exact div_mul_cancel₀ _ hp.ne'
  let v' := fun n => relEnergy s (b.V n) (b.T n) r
  have hvlim : Converges v' v := hrv ▸ (b.neg_limit hs).const_mul (r^2)
  have hmark (n) : ∃ i, 1/2 < b.maxAt n →
      i ∈ b.V n ∧ 1/2 ≤ b.rawSlope n i ∧ b.maxAt n = b.rawSlope n i := by
    rcases b.maxAt_cases n with h₁ | ⟨i,hi,_,h₁⟩
    · exact ⟨0,fun hh => (by linarith : False).elim⟩
    exact ⟨i,fun h => ⟨hi,h.le.trans h₁.le,h₁⟩⟩
  choose i hi using hmark
  have hw' := (b.max_limit hs ha).1.eventually_const_lt hw
  let E := fun n => ∑ j ∈ (b.V n).erase (i n), Trunc.error s (b.V n) (b.T n) (i n) j ^ 2
  let ε := fun n => Real.sqrt (E n)
  have hE : Converges E 0 := b.error_limit hs he
    (hw'.mono fun n hn => ⟨(hi n hn).1,(hi n hn).2.1⟩)
  have hε : Converges ε 0 := by simpa only [Real.sqrt_zero] using hE.sqrt
  let B := baseMass s
  have hpt : ∀ᶠ n in along,
      deficitLower (1/6) h z g B (x (s+1)) (v' n) (b.peakAt n) ≤
        degreeCost (1/6) h z (v' n)*((1-x s)*(Trunc.unit s-b.maxAt n)) +
          (2*z*B*Real.sqrt (g*v' n) + z^2*B*x (s+1)*g)*ε n := by
    filter_upwards [hw',b.mean_ready hs ha,(b.peak_limit hs).1.eventually_lt_const hm] with n hn hμ hpeak
    obtain ⟨hiv,hpos,hmax⟩ := hi n hn
    have hup := ((b.standard n).unate _ hiv).resolve_right (fun hd => by
      have h₀ : b.rawSlope n (i n) = -(b.T n).downSize s (b.V n) (i n) := hd.weight (by omega) _
      linarith [((b.T n).downSize_bounds hs (b.V n) (i n)).1])
    have herr : E n ≤ (ε n)^2 :=
      (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).ge
    have hX := finite_deficit hs hu (b.standard n) hiv hup (odds_strict hs).le
      (odds_times hs) hr hr' herr (Real.sqrt_nonneg _) (b.peak_fall hs hu n).1 hpeak.le
      (b.peak_fall hs hu n).2 (by norm_num : (0:ℝ) ≤ 1/6) hh hz
    have hV : 0 ≤ v' n := mul_nonneg (sq_nonneg _) (b.neg_bounds hs n).1
    have hdc : 0 ≤ degreeCost (1/6) h z (v' n) := by unfold degreeCost tangentCost;positivity
    refine hX.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hdc) le_rfl)
    apply (loss_upper hs hiv (b.standard n).nested).trans
    rw [hmax]
    exact mul_le_mul_of_nonneg_left (sub_le_sub hμ.2 le_rfl) (c_pos hs).le
  have hd : Converges (fun n => deficitLower (1/6) h z g B (x (s+1)) (v' n) (b.peakAt n))
      (deficitLower (1/6) h z g B (x (s+1)) v b.m) := by
    have hd : Continuous (fun a : ℝ × ℝ =>
        deficitLower (1/6) h z g B (x (s+1)) a.1 a.2) := by unfold deficitLower;fun_prop
    exact hd.continuousAt.tendsto.comp (hvlim.prodMk_nhds (b.peak_limit hs).1)
  have hrhs : Converges (fun n => degreeCost (1/6) h z (v' n)*((1-x s)*(Trunc.unit s-b.maxAt n)) +
      (2*z*B*Real.sqrt (g*v' n)+z^2*B*x (s+1)*g)*ε n)
      (degreeCost (1/6) h z v*((1-x s)*(Trunc.unit s-b.posMax)) +
        (2*z*B*Real.sqrt (g*v)+z^2*B*x (s+1)*g)*0) := by
    have hd : Continuous (fun a : ℝ × ℝ × ℝ =>
        degreeCost (1/6) h z a.1*((1-x s)*(Trunc.unit s-a.2.1)) +
        (2*z*B*Real.sqrt (g*a.1)+z^2*B*x (s+1)*g)*a.2.2) := by unfold degreeCost;fun_prop
    exact hd.continuousAt.tendsto.comp
      (hvlim.prodMk_nhds ((b.max_limit hs ha).1.prodMk_nhds hε))
  rw [mul_zero,add_zero] at hrhs
  exact le_of_tendsto_of_tendsto hd hrhs hpt

theorem pos_norm_small (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s) (ha : b.a < 1/10)
    (hm : b.m < 1/4) (he : b.MergeSmall) :
    b.posMax ≤ Trunc.unit s*(1-smallκ s*min b.ν (smallN s)) := by
  have hn := (b.initial hs hu ha).neg
  have hmn := (b.peak_limit hs).2
  obtain ⟨hU,_,_,_,_,_,_,_,_,_,_,hk,hN,_⟩ := (small_basics hs hs').1
  rcases le_or_gt b.posMax (1/2) with hl|hl
  · have hb : 1/2 ≤ Trunc.unit s*(1-smallκ s*smallN s) := by
      interval_cases s <;> norm_num [Trunc.unit,rho,p,baseMass,x,odds,q,smallκ,smallN]
    exact (hl.trans hb).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (min_le_right ..) hk.le)) hU.le)
  apply small_positive_cap hs hs' hn hmn hm.le
  exact b.scaled_deficit hs hu ha hm he hl (mul_nonneg (sq_nonneg _)
    (le_min hn hN.le)) ((mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg _)).trans_eq
      (b.ν_eq hs))

theorem pos_norm_large (hs : 7 ≤ s) (hu : Upper s) (ha : b.a < 1/10)
    (hm : b.m < 1/4) (he : b.MergeSmall) :
    b.posMax / Trunc.unit s ≤ Many.radius (min b.ν (negMax (p s))) := by
  have hs' : 3 ≤ s := by omega
  have hn := (b.initial hs' hu ha).neg
  have hn' : 0 ≤ negMax (p s) := by unfold negMax;linarith [(g_range hs).2]
  have hy := le_min hn hn'
  rcases le_or_gt b.posMax (1/2) with hl|hl
  · rw [Many.radius,div_le_div_iff₀ (unit_pos hs') (by positivity)]
    have h₁ := (min_le_right b.ν (negMax (p s))).trans (many_min hs).2.1
    linarith only [unit_lower hs',h₁,mul_le_mul_of_nonneg_right hl (by positivity :
      0 ≤ 1 + 105/100*min b.ν (negMax (p s)))]
  apply many_cap hs (b.peak_limit hs').2 hm.le hy (min_le_right ..) (b.max_limit hs' ha).2.2
  exact b.scaled_deficit hs' hu ha hm he hl (mul_nonneg (sq_nonneg _) hy)
    ((mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg _)).trans_eq (b.ν_eq hs'))

end
end FixT.Chain
