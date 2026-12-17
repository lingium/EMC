module

public import FixT.TruncPlaneRows

/-! The clipping slope and selection of the right endpoint of the logarithmic cost. -/

@[expose] public section
open Real
namespace FixT.Trunc
noncomputable section
namespace Plane

variable (F : Plane)

def lowerR := F.r+72/100+max ((72/100-1+F.g)/3) 0

def slopeCheck : Prop :=
  let m := F.lowerR
  let d := a2 F.g (1/3) F.γ - (1/3)^2*F.γ
  positiveQuad ((1/3)^2*m^2 + d*F.L m-F.g^2)
    (2*(1/3)^2*m+d*(F.L₁+2*F.L₂*m))
    ((1/3)^2+d*F.L₂) (3-m)

def cubicCheck : Prop :=
  let q := 1+F.g
  let z := (2*F.g-F.r)/4
  let a := 1+F.τ z/2-F.L₂
  let b := F.τ₁/8
  0 < F.τ₁ ∧ 78/1000 < a*q^2-F.L₀-F.L₁*q ∧
    -71/100 < 2*q*a+b*q^2+2*q*z-F.L₁ ∧
    18/10 < a+2*q*b+q-F.r+z+q/2 ∧ 0 < b+1+1/4

def constants : Prop :=
  0 < F.g ∧ F.g ≤ 1/3 ∧ 0 ≤ F.r ∧ 1+F.g ≤ F.lowerR ∧
  F.r+1021/1000+F.top ≤ 3 ∧
  0 ≤ F.g*F.γ ∧ 1+F.g ≤ expLo 16 (F.g*F.γ) ∧ F.γ ≤ (1+1/(1+F.g))/2 ∧
  0 < F.b ∧ F.γ ≤ F.a-F.b ∧ F.slopeCheck ∧ F.cubicCheck

variable {y z τ : ℝ}

theorem slope (hc : F.constants) (hi : F.inside y z) (hz : 0 ≤ z) :
    Slope F.g (1/3) F.γ (F.R y z) 0 := by
  obtain ⟨hg,_,_,h₁,h₂,h₃,h₄,h₅,_,_,hs,_⟩ := hc
  have hl : F.lowerR ≤ F.R y z := by
    unfold lowerR R
    exact add_le_add (add_le_add le_rfl hi.1)
      (max_le (by unfold inside bottom at hi; linarith only [hi.1,hi.2.2.1]) hz)
  have hu : F.R y z ≤ 3 := (add_le_add (add_le_add le_rfl hi.2.1) hi.2.2.2).trans h₂
  refine ⟨hg,by norm_num,?_,h₅,h₁.trans hl,le_rfl,?_⟩
  · rw [mul_comm,Real.log_le_iff_le_exp (by positivity)]
    exact h₄.trans (exp_lower (by decide) (by linarith)).2
  · rw [← rate_eq]
    have he := positiveQuad.eval hs (sub_nonneg.mpr hl) (sub_le_sub hu (le_refl _))
    unfold L at he ⊢
    linarith only [he]

theorem slope_to_base (hs : F.cubicCheck) (hg : 0 < F.g)
    (hz : F.bottom y ≤ z) (hr : 1+F.g ≤ F.R y z) :
    F.L (F.R y z) ≤ F.base y z + F.R y z ^ 2*F.τ z/2 := by
  let q := 1+F.g
  let w := F.R y z-q
  let z₀ := (2*F.g-F.r)/4
  let a := 1+F.τ z₀/2-F.L₂
  let b := F.τ₁/8
  have hw : 0 ≤ w := sub_nonneg.mpr hr
  have hq : 0 < q := by unfold q;positivity
  obtain ⟨hτ,h₁,h₂,h₃,h₄⟩ := hs
  have h₅ : 0 ≤ a*q^2-F.L₀-F.L₁*q+(2*q*a+b*q^2+2*q*z₀-F.L₁)*w+
      (a+2*q*b+q-F.r+z₀+q/2)*w^2+(b+1+1/4)*w^3 := by
    change 78/1000 < a*q^2-F.L₀-F.L₁*q at h₁
    change -71/100 < 2*q*a+b*q^2+2*q*z₀-F.L₁ at h₂
    change 18/10 < a+2*q*b+q-F.r+z₀+q/2 at h₃
    change 0 < b+1+1/4 at h₄
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂.le hw,
      mul_le_mul_of_nonneg_right h₃.le (sq_nonneg w),mul_nonneg h₄.le (pow_nonneg hw 3),
      sq_nonneg (360*w-71)]
  have h₆ : 0 ≤ (z-(z₀+w/4)) * ((2*q+w)*w+(q+w)^2*F.τ₁/2) := by
    refine mul_nonneg ?_ (by positivity)
    unfold bottom at hz
    unfold z₀ w R q
    linarith only [hz]
  have he : F.R y z = q+w := by unfold w;ring
  have hy : y = q+w-F.r-z := by unfold w R;ring
  rw [base,floorNum,he,hy]
  change F.L (q+w) ≤ (q+w)^2+(q+w-F.r-z)*(q+w-q)^2 +
    2*z*(q+w)*(q+w-q)+(q+w)^2*F.τ z/2
  unfold a b τ at h₅
  unfold L τ
  linarith only [h₅,h₆]

theorem comparison (hc : F.constants) (hck : F.checks) (hi : F.inside y z) (hz : 0 ≤ z)
    (ht : 0 ≤ τ) (ht' : τ ≤ F.τ z) :
    F.roof y z < (F.base y z + rate F.g (1/3) F.γ (F.R y z)*τ) *
      exp (-(F.γ*(y+2*z)+τ)) := by
  have hs := F.slope hc hi hz
  have hR := hs.level
  have hy := hi.1
  have hF : F.R y z ^ 2 ≤ F.base y z :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ y) (sq_nonneg _)))
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) (by linarith [hs.pos]))
        (sub_nonneg.mpr hR)))
  have hq := F.slope_to_base hc.2.2.2.2.2.2.2.2.2.2.2 hc.1 hi.2.2.1 hR
  have hF' := (sq_nonneg _).trans hF
  have hL : 0 ≤ F.L (F.R y z) := by rw [rate_eq]; exact hs.rate_nonneg
  have hτ := ht.trans ht'
  have he : F.L (F.R y z) ≤ F.base y z*(1+F.τ z/2) := by
    linarith only [hq,mul_le_mul_of_nonneg_right hF hτ]
  rw [← rate_eq]
  refine lt_of_lt_of_le ?_ (endpoint_min (c := F.γ*(y+2*z)) ht ht' hF' hL)
  rw [min_eq_right (endpoint_right hτ hF' he), exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _),
    mul_comm]
  exact sub_pos.mp (F.positive hck hi)

end Plane

set_option maxHeartbeats 4000000 in
theorem plane_constants {s : ℕ} (hs : 3 ≤ s) (hu : s ≤ 6) : (plane s).constants := by
  rcases (show s=3 ∨ s=4 ∨ s=5 ∨ s=6 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [plane,Plane.constants,Plane.lowerR,Plane.slopeCheck,Plane.cubicCheck,
      Plane.L,Plane.L₀,Plane.L₁,Plane.L₂,Plane.τ,Plane.τ₀,Plane.τ₁,Plane.a,Plane.b,
      tangentA,tangentB,logRatio4,a0,a1,a2,Plane.top,Plane.cubicCap,p,
      positiveQuad,expLo,num,den,max_def]

end
end FixT.Trunc
