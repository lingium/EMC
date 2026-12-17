module

public import FixT.TruncMarked

/-!
# Logarithmic cost of a clipped factor

Differentiating in g proves both interpolation inequalities directly.
This avoids integration of a rational function with a removable singularity.
-/

@[expose] public section

open Set Real
namespace FixT.Trunc
noncomputable section

variable {g u γ σ w : ℝ}

private def hermite (u x : ℝ) :=
  u*(1-u)^2*x - u^2*(1-u)*(x/(1+x)) +
    u^2*(3-2*u)*log (1+x) - log (1+x*u)

private theorem hermite_deriv (hu : 0 ≤ u) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (hermite u) (x^3*u^2*(1-u)^2/((1+x)^2*(1+x*u))) x := by
  have ha : 0 < 1+x := by positivity
  have hb : 0 < 1+x*u := by positivity
  have h := hasDerivAt_id' x
  have v := h.const_add 1
  have h₁ := (h.const_mul (u*(1-u)^2)).sub ((h.div v ha.ne').const_mul (u^2*(1-u)))
  have h₂ := (v.log ha.ne').const_mul (u^2*(3-2*u))
  have h₃ := (((h.mul_const u).const_add 1).log hb.ne')
  convert (h₁.add h₂).sub h₃ using 1
  · rfl
  field_simp
  ring

theorem log_chord (hg : 0 ≤ g) (hu : 0 ≤ u) (hu' : u ≤ 1) (hγ : log (1+g) ≤ γ*g) :
    log (1+g*u) ≤ g*u*(γ+(1-γ)*(1-u)-(1-2*γ+1/(1+g))*(1-u)*u) := by
  have hh : 0 ≤ hermite u g := by
    apply LogComparison.nonneg (f' := fun x => x^3*u^2*(1-u)^2/((1+x)^2*(1+x*u)))
      (u := g) (fun x hx => hermite_deriv hu hx.1) (by simp [hermite]) _ g ⟨hg,le_rfl⟩
    intro x hx
    have := hx.1
    positivity
  have h₁ := mul_le_mul_of_nonneg_left hγ (show 0 ≤ u^2*(3-2*u) from
    mul_nonneg (sq_nonneg _) (by linarith))
  unfold hermite at hh
  rw [show g / (1+g) = g * (1/(1+g)) by ring] at hh
  linarith only [hh,h₁]

def logRatio4 (x : ℝ) := 1-x/2+x^2/3-x^3/4+x^4/5

theorem log_series4 (hg : 0 ≤ g) : log (1+g) ≤ g*logRatio4 g := by
  let F := fun x : ℝ => x*logRatio4 x - log (1+x)
  have hd (x : ℝ) (hx : x ∈ Icc 0 g) : HasDerivAt F (x^5/(1+x)) x := by
    have hp : 0 < 1+x := by linarith [hx.1]
    have h := hasDerivAt_id' x
    have h₁ := ((((h.div_const 2).const_sub 1).add ((h.pow 2).div_const 3)).sub
      ((h.pow 3).div_const 4)).add ((h.pow 4).div_const 5)
    convert (h.mul h₁).sub ((h.const_add 1).log hp.ne') using 1
    · rfl
    norm_num
    field_simp
    ring
  apply sub_nonneg.mp
  refine LogComparison.nonneg hd (by simp [F]) ?_ g ⟨hg,le_rfl⟩
  intro x hx
  have := hx.1
  positivity

private def tangentGap (σ w x : ℝ) :=
  (w^2/σ^2*(3-2*w/σ))*log (1+x*σ^2) + w^2*(2*w/σ-2)*(x/(1+x*σ^2)) -
    log (1+x*w^2)

private theorem tangentGap_deriv (hσ : 0 < σ) {x : ℝ} (hx : 0 ≤ x) (w : ℝ) :
    HasDerivAt (tangentGap σ w)
      (w^2*x*(w-σ)^2*(1-x*σ*(σ+2*w))/((1+x*σ^2)^2*(1+x*w^2))) x := by
  have ha : 0 < 1+x*σ^2 := by positivity
  have hb : 0 < 1+x*w^2 := by positivity
  have h := hasDerivAt_id' x
  have v := (h.mul_const (σ^2)).const_add 1
  have h₁ := (v.log ha.ne').const_mul (w^2/σ^2*(3-2*w/σ))
  have h₂ := (h.div v ha.ne').const_mul (w^2*(2*w/σ-2))
  have h₃ := ((h.mul_const (w^2)).const_add 1).log hb.ne'
  convert (h₁.add h₂).sub h₃ using 1
  · rfl
  field_simp
  ring

def tangentB (g σ : ℝ) := 2/σ*(logRatio4 (g*σ^2)-1/(1+g*σ^2))
def tangentA (g σ : ℝ) := logRatio4 (g*σ^2) + σ*tangentB g σ

theorem log_tangent (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (hσ : 2/3 ≤ σ) (hσ' : σ ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    log (1+g*w^2) ≤ g*w^2*(tangentA g σ - tangentB g σ*w) := by
  have hs : 0 < σ := by linarith
  have hh : 0 ≤ tangentGap σ w g := by
    refine LogComparison.nonneg
      (f' := fun x => w^2*x*(w-σ)^2*(1-x*σ*(σ+2*w))/((1+x*σ^2)^2*(1+x*w^2)))
      (fun x hx => tangentGap_deriv hs hx.1 w) (by simp [tangentGap]) ?_ g ⟨hg,le_rfl⟩
    intro x hx
    have hp := hx.1
    have hn : 0 ≤ 1-x*σ*(σ+2*w) := by
      have h₁ := mul_le_mul (hx.2.trans hg') hσ' hs.le (by norm_num)
      nlinarith [mul_le_mul h₁ (show σ+2*w ≤ 3 by linarith) (by positivity) (by norm_num)]
    positivity
  have h₁ : 0 ≤ 3-2*w/σ := sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by linarith))
  have h₂ := mul_le_mul_of_nonneg_left (log_series4 (by positivity : 0 ≤ g*σ^2))
    (show 0 ≤ w^2/σ^2*(3-2*w/σ) by positivity)
  unfold tangentGap at hh
  have ha : w^2/σ^2*(3-2*w/σ)*(g*σ^2*logRatio4 (g*σ^2)) +
      w^2*(2*w/σ-2)*(g/(1+g*σ^2)) = g*w^2*(tangentA g σ - tangentB g σ*w) := by
    unfold tangentA tangentB
    field_simp
    ring
  linarith only [hh,h₂,ha]

end
end FixT.Trunc
