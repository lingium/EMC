module

public import FixT.TruncSmallLimit

/-! The comparison at the limiting slope also holds for nearby finite
moments with a continuous, vanishing correction. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube FixT.Trunc
namespace FixT.Trunc.Plane
noncomputable section
variable (F : Plane)

def slack (u : ℝ) :=
  let r := rate F.g (1/3) F.γ u
  max 0 (F.g^2 - ((1/3)^2*(u^2-F.γ*r)+a2 F.g (1/3) F.γ*r))

def expression (y z τ : ℝ) :=
  let u := F.R y z
  (F.base y z + rate F.g (1/3) F.γ u*τ-F.slack u/4*y) *
    Real.exp (-(F.γ*(y+2*z)+τ))

theorem expression_continuous : Continuous (fun x : ℝ × ℝ × ℝ => F.expression x.1 x.2.1 x.2.2) := by
  simp only [expression,slack,base,floorNum,R,rate]
  fun_prop

theorem slack_zero {u : ℝ} (h : Slope F.g (1/3) F.γ u 0) : F.slack u = 0 := by
  exact max_eq_left (sub_nonpos.mpr (by simpa only [add_zero] using h.compare))

theorem slack_slope {u v : ℝ} (h : Slope F.g (1/3) F.γ u 0) (hv : 1+F.g ≤ v) :
    Slope F.g (1/3) F.γ v (F.slack v) := by
  refine ⟨h.pos,h.step,h.lower,h.upper,hv,le_max_left ..,?_⟩
  rw [add_comm _ (F.slack v)]
  exact sub_le_iff_le_add.mp (le_max_right ..)

theorem expression_lower {s : ℕ} (hs : 3 ≤ s) (hg : F.g = p s)
    (hr : 0 ≤ F.r) {u : ℝ} (hsl : Slope F.g (1/3) F.γ u 0)
    {V : Edge} {w : Weights} (hw : ∀ i ∈ V, |w i| ≤ 1)
    (ht : ∀ i ∈ V, -1 ≤ (1+1/3)*w i)
    (hu : 1+F.g ≤ F.R (variance (p s) V w) (lift (p s) (1/3) V w)) :
    F.expression (variance (p s) V w) (lift (p s) (1/3) V w)
      (charge (p s) F.γ V w (capped (1/3) w)) ≤ moment (p (s+1)) (p s) V w F.r := by
  let v := F.R (variance (p s) V w) (lift (p s) (1/3) V w)
  have hR : target (p s) V w (capped (1/3) w) F.r = v := by rw [target_eq];rfl
  have hd : Slope (p s) (1/3) F.γ (target (p s) V w (capped (1/3) w) F.r) (F.slack v) := by
    rw [hR]
    simpa only [hg] using F.slack_slope hsl hu
  obtain ⟨hp,hp',he,_,hg'⟩ := conditional_bias hs
  have h₁ := product_slope_bound hp.le hp'.le he hg' hd hw (cap_abs ht) (fun _ _ => rfl) hr
  dsimp only at h₁
  rw [hR] at h₁
  simp only [expression,base,hg]
  exact h₁

end
end FixT.Trunc.Plane

namespace FixT.Chain
noncomputable section
variable {s : ℕ} (b : Chain s)

private theorem small_rad (hs : 3 ≤ s) (hs' : s ≤ 6) :
    1+(plane s).g < (plane s).r+72/100 := by
  interval_cases s <;> norm_num [plane,p]


theorem slope_limit (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s) (ha : b.a < 1/10)
    (hm : b.m < 1/4) {τ : ℝ} (hτ : Converges b.costAt τ)
    (hi : (plane s).inside b.y (b.raised (1/3))) :
    let F := plane s
    let z := b.raised (1/3)
    (F.base b.y z + Trunc.rate F.g (1/3) F.γ (F.R b.y z)*τ) *
      Real.exp (-(F.γ*(b.y+2*z)+τ)) ≤ angular s (angle s true) b.a b.L b.y := by
  intro F z
  obtain ⟨hz,hz₀,_⟩ := b.bump_limit hs hu ha hm (by norm_num : (0:ℝ) ≤ 1/3)
  have hy := b.y_limit hs
  have hh : Converges (fun n => F.expression (b.yAt n) (b.bumpAt (1/3) n) (b.costAt n))
      (F.expression b.y z τ) := by
    have h := F.expression_continuous.continuousAt.tendsto.comp
      (hy.prodMk_nhds (hz.prodMk_nhds hτ))
    simpa only [Function.comp_def,Converges,z,yAt] using h
  have hc : F.constants := plane_constants hs hs'
  have hsl : Slope F.g (1/3) F.γ (F.R b.y z) 0 := F.slope hc hi hz₀
  have hR : 1+F.g < F.R b.y z := by
    have hx := small_rad hs hs'
    exact hx.trans_le ((add_le_add le_rfl hi.1).trans (le_add_of_nonneg_right hz₀))
  have hr := (((hy.const_add F.r).add hz)).eventually_const_lt hR
  have hlow : F.expression b.y z τ ≤ angular s (angle s true) b.a b.L b.y := by
    apply b.few_angular hs hs' hu true _ _ hh
    filter_upwards [b.norm_range hs hu ha hm,hr] with n hn hu'
    have hg : F.g = p s := (roof_checks hs hs').1
    have hrad : (angle s true).r = F.r := (roof_checks hs hs').2.1
    rw [hrad]
    exact F.expression_lower hs hg hc.2.2.1 hsl (fun i hi => (hn i hi).1)
      (fun i hi => (hn i hi).2 _ (by norm_num) (by norm_num)) hu'.le
  simp only [Plane.expression,F.slack_zero hsl,zero_div,zero_mul,sub_zero] at hlow
  exact hlow

theorem few_high (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s) (H : b.Heads)
    (he : b.MergeSmall) (ha : b.a < 1/10) (hm : b.m < 1/4)
    (hn : b.ν ≤ smallN s) (hy : 72/100 ≤ b.y)
    (h₃ : thirdInput s b.a b.y b.ν b.thirdLimit true) :
    ∃ Z τ, High s b.a b.y b.ν b.L b.thirdLimit Z τ := by
  let z := b.raised (1/3)
  have h := b.initial hs hu ha
  have hy' := (h.fine (small_basics hs hs').1 hn).le
  have hcap := cube_bound hs hs' hy hy' h.middle h.small h.neg hn (third_input h₃)
  have htop : cubeCap s = (plane s).cubicCap := by
    rw [cubeCap,Plane.cubicCap,(roof_checks hs hs').1]
  rw [htop] at hcap
  have hcube := b.few_cubic hs hu ha hm
  have hz₁ : z ≤ (plane s).top :=
    hcube.trans (mul_le_mul_of_nonneg_left hcap (by norm_num))
  obtain ⟨hg,hhead⟩ := b.small_head H hs hs' hu he ha hm hn
  have hz₀ := (b.bump_limit hs hu ha hm (by norm_num : (0:ℝ) ≤ 1/3)).2.1
  have hbot : (plane s).bottom b.y ≤ z := by
    rw [Plane.bottom,(roof_checks hs hs').1]
    unfold z
    linarith only [hhead,hg]
  obtain ⟨τ,hτ,hτ₀,hτ'⟩ := b.cost_limit hs hs' hu ha hm
  exact ⟨z,τ,hhead,hz₀,hcube,hτ₀,hτ',b.slope_limit hs hs' hu ha hm hτ ⟨hy,hy',hbot,hz₁⟩⟩

end
end FixT.Chain
