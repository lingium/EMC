module

public import FixT.SpreadLoss

/-! Charging the clipped variance to the first s positive coordinates. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube FixT.Trunc
namespace FixT.Spread
noncomputable section

variable {V H : Edge} {s : ℕ} {w : Trunc.Weights} {W θ : ℝ}

def thresholdGap (g θ W : ℝ) := (1-W)*(1-g+(1/(1-θ)-9/5)*W)

theorem threshold_sum (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s)
    (hd : 5/9 ≤ ∑ i ∈ H, (1-w i)) (ht : ∀ i ∈ V \ H, w i ≤ θ)
    (hw : ∀ i ∈ V, w i ≤ W) (hl : 64/100 ≤ θ) (hu : θ ≤ 3/4)
    (hW : θ ≤ W) (hW' : W ≤ 1) :
    thresholdGap (p s) θ W ≤ 1-p s-Trunc.threshold (p s) θ V w := by
  let g := p s
  have hg : 0 < g := (probs hs).1
  have hgs : g*(s:ℝ) = 1 := by
    have hp : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
    unfold g p
    field_simp
  have hg₁ : g ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hx : 0 < 1-θ := by linarith
  have h₀ : 0 ≤ W := by linarith
  let f := fun i => w i*max (w i-θ) 0
  have hr : ∑ i ∈ V, f i = ∑ i ∈ H, f i := by
    symm
    exact sum_subset hH fun i hi hn => by
      unfold f
      rw [max_eq_right (sub_nonpos.mpr (ht i (mem_sdiff.mpr ⟨hi,hn⟩))),mul_zero]
  have hup (i : ℕ) (hi : i ∈ H) : f i ≤ W*(W-θ) := by
    have he := hw i (hH hi)
    exact mul_le_mul he (max_le (sub_le_sub he le_rfl) (sub_nonneg.mpr hW)) (le_max_right ..) h₀
  have hau : g*∑ i ∈ H, f i ≤ W*(W-θ) := by
    have he := mul_le_mul_of_nonneg_left (sum_le_sum hup) hg.le
    rwa [sum_const,nsmul_eq_mul,hh,← mul_assoc,hgs,one_mul] at he
  let z := 9/5*(1-θ)
  have hz : g ≤ z := by unfold z;linarith
  have hz₁ : z ≤ 1 := by unfold z;linarith
  have hmain : g*∑ i ∈ H, f i ≤
      z*(W*((1-θ)-5/9*g)) + (1-z)*(W*(W-θ)) := by
    by_cases h : ∀ i ∈ H, θ < w i
    · have hpoint : ∑ i ∈ H, f i ≤ W * ∑ i ∈ H, (w i-θ) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        unfold f
        rw [max_eq_left (sub_nonneg.mpr (h i hi).le)]
        exact mul_le_mul_of_nonneg_right (hw i (hH hi)) (sub_nonneg.mpr (h i hi).le)
      have hsum : g*(∑ i ∈ H, (w i-θ)) ≤ 1-θ-5/9*g := by
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hh] at hd ⊢
        linarith only [mul_le_mul_of_nonneg_left hd hg.le,hgs,congrArg (· * θ) hgs]
      have hfirst : g*∑ i ∈ H, f i ≤ W*(1-θ-5/9*g) := by
        linarith only [mul_le_mul_of_nonneg_left hpoint hg.le,mul_le_mul_of_nonneg_left hsum h₀]
      linarith only [mul_le_mul_of_nonneg_left hfirst (hg.le.trans hz),
        mul_le_mul_of_nonneg_left hau (sub_nonneg.mpr hz₁)]
    push Not at h
    obtain ⟨i,hi,hi'⟩ := h
    have he : g*∑ j ∈ H, f j ≤ (1-g)*(W*(W-θ)) := by
      rw [← add_sum_erase _ _ hi,show f i = 0 by unfold f;rw [max_eq_right
        (sub_nonpos.mpr hi'),mul_zero],zero_add]
      apply (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
        hup j (mem_of_mem_erase hj)) hg.le).trans
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,hh,Nat.cast_sub (by omega : 1 ≤ s),
        Nat.cast_one,← mul_assoc,mul_sub,hgs,mul_one]
    have ha := mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) h₀) (sub_nonneg.mpr hW')
    unfold z at *
    linarith only [ha,he]
  rw [Trunc.threshold,show (∑ i ∈ V, w i*max (w i-θ) 0) = _ from hr,thresholdGap]
  change (1-W)*(1-g+(1/(1-θ)-9/5)*W) ≤ 1-g-g/(1-θ)*(∑ i ∈ H, f i)
  unfold z at hmain
  field_simp
  linarith only [hmain]

end
end FixT.Spread

namespace FixT.Chain
noncomputable section

variable {s : ℕ} (b : Chain s)

def bumpAt (h : ℝ) (n : ℕ) := Trunc.lift (p s) h (b.V n) (b.normSlope n)
def raised (h : ℝ) := along.limUnder (b.bumpAt h)

theorem bump_limit (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4)
    {h : ℝ} (hh : 0 ≤ h) :
    Converges (b.bumpAt h) (b.raised h) ∧
    0 ≤ b.raised h ∧ b.raised h ≤ h*b.y := by
  have hb : ∀ᶠ n in along, 0 ≤ b.bumpAt h n ∧
      b.bumpAt h n ≤ h*Trunc.variance (p s) (b.V n) (b.normSlope n) := by
    filter_upwards [b.norm_range hs hu ha hm] with n hn
    exact bump_bounds (probs hs).1.le hh (fun i hi => (hn i hi).1) (t := capped h (b.normSlope n))
      (fun _ _ => rfl)
  have h₁ := (b.y_limit hs).const_mul h
  obtain ⟨r,hr,hh'⟩ := bounded_limit (a := 0) (b := h*b.y+1) (f := b.bumpAt h)
    ((hb.and (h₁.eventually_lt_const (show h*b.y < h*b.y+1 by linarith))).mono
      fun _ hn => ⟨hn.1.1,hn.1.2.trans hn.2.le⟩)
  rw [raised,hh'.limUnder_eq]
  exact ⟨hh',hr.1,le_of_tendsto_of_tendsto hh' h₁ (hb.mono fun _ hn => hn.2)⟩

theorem threshold_limit (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4)
    {h : ℝ} (hh : 0 < h) :
    Converges (fun n => Trunc.threshold (p s) (1/(1+h)) (b.V n) (b.normSlope n))
      (b.y-b.raised h/h) := by
  apply ((b.y_limit hs).sub ((b.bump_limit hs hu ha hm hh.le).1.div_const h)).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [bumpAt,lift_threshold hh,mul_div_cancel_left₀ _ hh.ne',sub_sub_cancel]

namespace Heads
open FixT.Spread
variable {b} (H : b.Heads)

theorem tail_cutoff (hs : 3 ≤ s) :
    ∀ᶠ n in along, ∀ i ∈ b.V n \ H.H n, b.normSlope n i ≤ 64/100 := by
  have hU := unit_pos hs
  have hε := sub_pos.mpr (H.limit.trans_lt (tail_cut hs))
  filter_upwards [H.tail _ hε] with n hn i hi
  change (Trunc.unit s)⁻¹*b.rawSlope n i ≤ 64/100
  rw [inv_mul_le_iff₀ hU]
  have hh := slope_mono hs (b.standard n) (mem_sdiff.mp hi).1
  change (0 ≤ b.rawSlope n i ∧ b.rawSlope n i ≤ b.fullSlope n i ∧ _) ∨
    (_ ∧ _ ∧ b.rawSlope n i ≤ 0) at hh
  rcases hh with ⟨_,hh,_⟩|⟨_,_,hh⟩
  · linarith only [hh,hn i hi]
  · exact hh.trans (by positivity)

include H in
theorem threshold_gap (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4)
    {h W : ℝ} (hh : 0 < h) (hl : 64/100 ≤ 1/(1+h)) (hr : 1/(1+h) ≤ 3/4)
    (hW : 1/(1+h) ≤ W) (hW' : W ≤ 1) (ht : b.posMax / Trunc.unit s ≤ W) :
    thresholdGap (p s) (1/(1+h)) W ≤ 1-p s-(b.y-b.raised h/h) := by
  let M := fun n => max W (b.maxAt n/Trunc.unit s)
  have hU := unit_pos hs
  have hmax : Converges M W := by
    have he := tendsto_const_nhds (x := W) |>.max ((b.max_limit hs ha).1.div_const (Trunc.unit s))
    rwa [max_eq_left ht] at he
  have hc : Continuous (thresholdGap (p s) (1/(1+h))) := by unfold thresholdGap;fun_prop
  apply le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hmax)
    ((b.threshold_limit hs hu ha hm hh).const_sub (1-p s))
  filter_upwards [H.deficit hs ha,H.sub,H.size,H.tail_cutoff hs,b.max_bounds hs ha]
    with n hd hsub hsize htail hbound
  apply threshold_sum hs hsub hsize hd (fun i hi => (htail i hi).trans hl) _ hl hr
    (hW.trans (le_max_left ..)) (max_le hW' ((div_le_one hU).mpr hbound.2))
  intro i hi
  change (Trunc.unit s)⁻¹*b.rawSlope n i ≤ _
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (b.maxAt_le n hi) hU.le).trans (le_max_right ..)

end Heads
end
end FixT.Chain
