module

public import FixT.TruncLog

/-! One common slope controls the extra cost in the denominator and the
gain in the numerator. The slack δ permits passage to a scalar limit. -/

@[expose] public section

open Real
namespace FixT.Trunc
noncomputable section

def a0 (h γ : ℝ) := γ*h^2
def a1 (h γ : ℝ) := (1+h)^2*(1-γ)
def a2 (g h γ : ℝ) := (1+h)^2*(1-2*γ+1/(1+g))
def rate (g h γ R : ℝ) :=
  (h^2*R^2 + g*(2*(1+h)*R-2-g))/(a0 h γ + a1 h γ)

/-- A positive logarithmic excess is charged only on the uncapped factors. -/
def excess (g γ t : ℝ) := max (log (1+g*t^2) - γ*g*t^2) 0
def cost (g γ w t : ℝ) := γ*g*(t-w)^2 + excess g γ t
def increment (g w t : ℝ) := g*w*(t-w)
def baseline (g R w t : ℝ) :=
  g*w^2*(R-(1+g))^2 + 2*increment g w t*R*(R-(1+g))

structure Slope (g h γ R δ : ℝ) : Prop where
  pos : 0 < g
  step : 1/8 ≤ h
  lower : log (1+g) ≤ γ*g
  upper : γ ≤ (1 + 1/(1+g))/2
  level : 1+g ≤ R
  slack : 0 ≤ δ
  compare : g^2 ≤ h^2*(R^2 - γ*rate g h γ R) + a2 g h γ*rate g h γ R + δ

variable {g h γ R δ w t : ℝ}

theorem gamma_lower (hg : 0 < g) (hl : log (1+g) ≤ γ*g) : 1/(1+g) ≤ γ := by
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1+g))
  rw [Real.log_inv] at hh
  have hx : g/(1+g) ≤ γ*g := by
    rw [show g/(1+g) = 1-(1+g)⁻¹ by field_simp;ring]
    linarith
  apply le_of_mul_le_mul_right _ hg
  rw [div_mul_eq_mul_div,one_mul]
  exact hx

theorem gamma_upper (hg : 0 < g) (hu : γ ≤ (1 + 1/(1+g))/2) : γ < 1 := by
  have hs : 1/(1+g) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

namespace Slope
variable (d : Slope g h γ R δ)

include d
theorem gamma : 0 ≤ γ ∧ γ < 1 :=
  ⟨(by have := d.pos; positivity : 0 ≤ 1/(1+g)).trans (gamma_lower d.pos d.lower),gamma_upper d.pos d.upper⟩

theorem alpha : 0 ≤ a2 g h γ ∧ a2 g h γ ≤ a1 h γ := by
  unfold a2 a1
  constructor
  · exact mul_nonneg (sq_nonneg _) (by linarith only [d.upper])
  exact mul_le_mul_of_nonneg_left (by linarith only [gamma_lower d.pos d.lower]) (sq_nonneg _)

theorem denominator : 0 < a0 h γ + a1 h γ := by
  have hγ := d.gamma
  have hh : 0 < h := by linarith only [d.step]
  unfold a0 a1
  exact add_pos_of_nonneg_of_pos (mul_nonneg hγ.1 (sq_nonneg _))
    (mul_pos (by positivity) (sub_pos.mpr hγ.2))

theorem rate_eq : rate g h γ R * (a0 h γ + a1 h γ) =
    h^2*R^2 + g*(2*(1+h)*R-2-g) := div_mul_cancel₀ _ d.denominator.ne'

theorem rate_nonneg : 0 ≤ rate g h γ R := by
  have hg := d.pos
  have hr := d.level
  have hh : 0 < h := by linarith only [d.step]
  have hp : 0 < R := by linarith
  exact div_nonneg (add_nonneg (by positivity)
    (mul_nonneg hg.le (by linarith [mul_pos hh hp]))) d.denominator.le

theorem rate_upper : γ * rate g h γ R ≤ R^2 := by
  have hg := d.pos
  have hγ := d.gamma.1
  have hu : γ*(2+2*g) ≤ 2+g := by
    have h := mul_le_mul_of_nonneg_right d.upper (by positivity : 0 ≤ 1+g)
    rw [div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ (by positivity : 1+g ≠ 0)] at h
    linarith
  have he := d.rate_eq
  unfold a0 a1 at he
  apply le_of_mul_le_mul_right _ d.denominator
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2+g)
  unfold a0 a1
  linarith only [congrArg (fun y => (2+g)*γ*y) he,
    mul_le_mul_of_nonneg_right hu (sq_nonneg ((1+h)*R)),
    mul_nonneg (mul_nonneg hγ hg.le) (sq_nonneg ((1+h)*R-2-g))]

theorem local_extra (ht : |t| ≤ 1) :
    excess g γ t ≤ g*t^2*((1-γ)*(1-t^2) - (1-2*γ+1/(1+g))*(1-t^2)*t^2) := by
  have hsq : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  refine max_le ?_ ?_
  · linarith only [log_chord d.pos.le (sq_nonneg _) hsq d.lower]
  have h₁ : 0 ≤ 1 - 2*γ + 1/(1+g) := by linarith only [d.upper]
  have h₂ := gamma_lower d.pos d.lower
  have hh : 0 ≤ (1-γ) - (1-2*γ+1/(1+g))*t^2 := by
    linarith only [mul_le_mul_of_nonneg_left hsq h₁,h₂]
  exact mul_nonneg (mul_nonneg d.pos.le (sq_nonneg _))
    (by linarith only [mul_nonneg hh (sub_nonneg.mpr hsq)])

theorem per_weight {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (R-(1+g))^2 + 2*h*R*(R-(1+g)) +
      rate g h γ R*(a0 h γ + a1 h γ*b - a2 g h γ*b*(1-b)) ≤
        ((1+h)*R-(1+g)+g*b)^2 + δ/4 := by
  let L := rate g h γ R
  let X := h^2*(R^2 - γ*L)
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr d.rate_upper)
  have hleft : 0 ≤ (1-b)*(X + (a2 g h γ*L-g^2+δ)*b) := by
    refine mul_nonneg (sub_nonneg.mpr hb') ?_
    have hs : 0 ≤ X + a2 g h γ*L-g^2+δ := by
      unfold X L
      linarith only [d.compare]
    linarith only [mul_nonneg (sub_nonneg.mpr hb') hX,mul_nonneg hb hs]
  have he := d.rate_eq
  unfold a0 at he ⊢
  unfold X L at hleft
  linarith only [hleft,congrArg (fun y => b*y) he,mul_nonneg d.slack (sq_nonneg (b-1/2))]

theorem per_coord (ht : |t| ≤ 1) (hc : t = min 1 ((1+h)*w)) :
    baseline g R w t + rate g h γ R * cost g γ w t ≤
      g * (R*t-w*(1+g*t^2))^2 + δ/4*(g*w^2) := by
  have hv : 0 ≤ g*w^2 := mul_nonneg d.pos.le (sq_nonneg _)
  rcases le_total 1 ((1+h)*w) with ha | ha
  · rw [hc,min_eq_left ha,cost,excess,one_pow,mul_one,mul_one,max_eq_right (sub_nonpos.mpr d.lower)]
    unfold baseline increment
    linarith only [mul_nonneg (div_nonneg d.slack (by norm_num : (0:ℝ) ≤ 4)) hv,
      mul_le_mul_of_nonneg_right d.rate_upper (mul_nonneg d.pos.le (sq_nonneg (1-w)))]
  have he := d.local_extra ht
  have hsq : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hp := mul_le_mul_of_nonneg_left (d.per_weight (sub_nonneg.mpr hsq)
    (sub_le_self _ (sq_nonneg t))) hv
  have hcost : cost g γ w t ≤
      g*w^2*(a0 h γ + a1 h γ*(1-t^2) - a2 g h γ*(1-t^2)*(1-(1-t^2))) := by
    unfold cost a0 a1 a2
    rw [hc,min_eq_right ha] at he ⊢
    linarith only [he]
  have hh := mul_le_mul_of_nonneg_left hcost d.rate_nonneg
  unfold baseline increment
  rw [hc,min_eq_right ha] at hh hp ⊢
  linarith only [hh,hp]

end Slope
end
end FixT.Trunc
