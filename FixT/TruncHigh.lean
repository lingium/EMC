module

public import FixT.TruncRoof

/-! The high variance contradiction for an actual weighted sum on a finite cube. -/

@[expose] public section
open LargeKT
namespace FixT.Trunc
noncomputable section

theorem small_high {s : ℕ} (hs : 3 ≤ s) (hs' : s ≤ 6)
    {a y n L : ℝ} (h : Initial s a y n L) (hy : 72/100 ≤ y)
    (hn : n ≤ smallN s) (hj : a+smallD s*n ≤ smallA s)
    {V : Edge} {w : Weights} (hw : ∀ i ∈ V, |w i| ≤ 1)
    (hw' : ∀ i ∈ V, -1 ≤ (1+1/3)*w i) (hv : variance (p s) V w = y)
    (h₃ : y-third (p s) V w ≤ cubeCap s)
    (hhead : headGap s n ≤ 1-p s-threshold (p s) (3/4) V w)
    (hupper : moment (p (s+1)) (p s) V w (angle s true).r ≤
      angular s (angle s true) a L y) : False := by
  let F := plane s
  let t := capped (1/3) w
  let Z := lift (p s) (1/3) V w
  let τ := charge (p s) F.γ V w t
  have hg : F.g = p s := (roof_checks hs hs').1
  have hr : (angle s true).r = F.r := (roof_checks hs hs').2.1
  have hc := plane_constants hs hs'
  change F.constants at hc
  obtain ⟨hgp,hgu,hrp,_,_,hgp',hge,hgu',hb,ha,_⟩ := id hc
  obtain ⟨hp,hp',he,hg₀,hg₁⟩ := conditional_bias hs
  have hcubic : cubeCap s = F.cubicCap := by rw [cubeCap,Plane.cubicCap,hg]
  have hz : headGap s n ≤ 1-p s-y+3*Z := by
    have hh := lift_threshold (by norm_num : (0:ℝ)<1/3) (p s) V w
    rw [hv,show (1:ℝ)/(1+1/3)=3/4 by norm_num] at hh
    unfold Z
    linarith only [hh,hhead]
  have hz₀ : 0 ≤ Z := (bump_bounds hg₀.le (by norm_num : (0:ℝ) ≤ 1/3) hw
    (fun _ _ => rfl)).1
  have hz₁ : Z ≤ F.top := by
    have hh := lift_cube hg₀.le (by norm_num : (0:ℝ) ≤ 1/3) hw
    rw [hv] at hh
    rw [hcubic] at h₃
    exact hh.trans (by rw [Plane.top];linarith only [h₃])
  have hglog : Real.log (1+p s) ≤ F.γ*p s := by
    rw [← hg,mul_comm,Real.log_le_iff_le_exp (by positivity)]
    exact hge.trans (exp_lower (by decide) (by linarith)).2
  have hγ := (by positivity : 0 ≤ 1/(1+p s)).trans (gamma_lower hg₀ hglog)
  have hp₁ : p s ≤ 1/3 := hg ▸ hgu
  have ht : ∀ i ∈ V, |t i| ≤ 1 := cap_abs hw'
  have ht₀ : 0 ≤ τ := charge_nonneg hg₀.le hγ _ _ _
  have ht₁ : τ ≤ F.τ Z := by
    have hh := charge_cube hg₀ hp₁ (by norm_num : (0:ℝ) < 1/3) hglog
      (le_refl (2/3)) (by norm_num)
      (by simpa only [Plane.b,hg] using hb.le)
      (by simpa only [Plane.a,Plane.b,hg] using ha) hw ht
    rw [hv] at hh
    apply hh.trans
    rw [Plane.tau_cap,Plane.a,Plane.b,hg]
    unfold capCost
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _)
      (by simpa only [Plane.b,hg] using hb.le))
    apply sub_le_sub _ le_rfl
    exact mul_le_mul_of_nonneg_left (h₃.trans_eq hcubic) (by norm_num)
  have hbot : F.bottom y ≤ Z := by
    have hκ := (small_basics hs hs').1.2.2.2.2.2.2.2.2.2.2.2.1
    have hcap := (small_checks hs hs' true).2.2.2.2.2.2.2.2.1
    have hu := (small_checks hs hs' true).1.2.1
    have h₀ : 0 < 1-smallκ s*smallN s := pos_of_mul_pos_right hcap hu.le
    have h₁ : 0 ≤ 1-smallκ s*n := by
      linarith only [h₀,mul_le_mul_of_nonneg_left hn hκ.le]
    have hh : 0 ≤ headGap s n :=
      mul_nonneg (mul_nonneg hκ.le h.neg) (add_nonneg (sub_nonneg.mpr hg₁) (by positivity))
    rw [Plane.bottom,hg]
    linarith only [hh,hz]
  have hi : F.inside y Z := ⟨hy,(h.fine (small_basics hs hs').1 hn).le,hbot,hz₁⟩
  have hR : target (p s) V w t F.r = F.R y Z := by rw [target_eq,hv];rfl
  have hslope : Slope (p s) (1/3) F.γ (target (p s) V w t F.r) 0 := by
    rw [hR]
    simpa only [hg] using F.slope hc hi hz₀
  have hlow := product_slope_bound hp.le hp'.le he hg₁ hslope hw ht (fun _ _ => rfl) hrp
  dsimp only at hlow
  rw [hR,hv,zero_div,zero_mul,sub_zero] at hlow
  rw [hr] at hupper
  apply high_inconsistent hs hs' h hy hn hj hz hz₀ hz₁ ht₀ ht₁
  dsimp only
  rw [show (plane s).g = p s from hg]
  unfold Plane.base
  rw [show (plane s).g = p s from hg]
  exact hlow.trans hupper

end
end FixT.Trunc
