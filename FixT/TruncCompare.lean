module

public import FixT.TruncSlope

/-! Summing the local slope bounds and removing the auxiliary logarithmic cost. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Real
namespace FixT.Trunc
noncomputable section

def bump (g : ℝ) (V : Edge) (w t : Weights) :=
  ∑ i ∈ V, increment g (w i) (t i)
def charge (g γ : ℝ) (V : Edge) (w t : Weights) :=
  ∑ i ∈ V, cost g γ (w i) (t i)
def floorNum (g R y z : ℝ) := R^2 + y*(R-(1+g))^2 + 2*z*R*(R-(1+g))

variable {g z h r γ R δ : ℝ} {V : Edge} {w t : Weights}

theorem target_eq (g : ℝ) (V : Edge) (w t : Weights) (r : ℝ) :
    target g V w t r = r + variance g V w + bump g V w t := by
  rw [target,variance,bump,add_assoc,mul_sum,mul_sum,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by unfold increment; ring

theorem denominator_bound (hg : 0 ≤ g) (γ : ℝ) (V : Edge) (w t : Weights) :
    denom g V t ≤ exp (γ * (variance g V w + 2*bump g V w t) + charge g γ V w t) := by
  rw [← log_le_iff_le_exp (denom_pos hg ..),denom,log_prod (fun _ _ => by positivity),
    variance,bump,charge,mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold increment cost excess
  linarith only [le_max_left (log (1+g*t i^2)-γ*g*t i^2) 0]

theorem numerator_bound (d : Slope g h γ R δ) (ht : ∀ i ∈ V, |t i| ≤ 1)
    (hc : ∀ i ∈ V, t i = capped h w i) :
    floorNum g R (variance g V w) (bump g V w t) +
      rate g h γ R * charge g γ V w t - δ/4 * variance g V w ≤
        R^2 + g * ∑ i ∈ V, (gain g R w t i)^2 := by
  have hh := sum_le_sum (s := V) fun i hi => d.per_coord (ht i hi) (hc i hi)
  have he : ∑ i ∈ V, baseline g R (w i) (t i) =
      variance g V w * (R-(1+g))^2 + 2*bump g V w t*R*(R-(1+g)) := by
    unfold variance bump baseline
    rw [sum_add_distrib,← sum_mul,← mul_sum,← sum_mul,← sum_mul,← mul_sum]
  rw [sum_add_distrib,sum_add_distrib,he,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hh
  unfold floorNum charge variance gain at *
  linarith only [hh]

theorem product_slope_bound (hz : 0 ≤ z) (hz' : z ≤ 1) (he : g*(1-z) = z) (hg' : g ≤ 1)
    (d : Slope g h γ (target g V w t r) δ)
    (hw : ∀ i ∈ V, |w i| ≤ 1) (ht : ∀ i ∈ V, |t i| ≤ 1)
    (hc : ∀ i ∈ V, t i = capped h w i) (hr : 0 ≤ r) :
    let y := variance g V w
    let Z := bump g V w t
    let R := target g V w t r
    let τ := charge g γ V w t
    (floorNum g R y Z + rate g h γ R * τ - δ/4*y) * exp (-(γ*(y+2*Z)+τ)) ≤
      moment z g V w r := by
  dsimp only
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (moment ..)]
  exact (numerator_bound d ht hc).trans
    ((product_linear hz hz' he d.pos.le hg' d.step hw ht hc hr d.level).trans
      (mul_le_mul_of_nonneg_right (denominator_bound d.pos.le γ V w t) (moment_nonneg hz hz' ..)))

theorem increment_bounds (hg : 0 ≤ g) (hh : 0 ≤ h) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : b = min 1 ((1+h)*a)) :
    0 ≤ increment g a b ∧ increment g a b ≤ h*(g*a^2) ∧
      g*(b-a)^2 ≤ h*increment g a b := by
  unfold increment
  rcases le_total 1 ((1+h)*a) with hx|hx
  · rw [hb,min_eq_left hx]
    have ha' : 0 ≤ a := by nlinarith [mul_nonneg hh (abs_nonneg a)]
    have hy := sub_nonneg.mpr (abs_le.mp ha).2
    exact ⟨mul_nonneg (mul_nonneg hg ha') hy,
      by linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hg ha')],
      by linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hg hy)]⟩
  · rw [hb,min_eq_right hx]
    exact ⟨by linarith only [mul_nonneg (mul_nonneg hg hh) (sq_nonneg a)],
      le_of_eq (by ring), le_of_eq (by ring)⟩

theorem bump_bounds (hg : 0 ≤ g) (hh : 0 ≤ h) (hw : ∀ i ∈ V, |w i| ≤ 1)
    (hc : ∀ i ∈ V, t i = capped h w i) :
    0 ≤ bump g V w t ∧ bump g V w t ≤ h * variance g V w := by
  have h₁ (i) (hi : i ∈ V) := increment_bounds hg hh (hw i hi) (hc i hi)
  refine ⟨sum_nonneg fun i hi => (h₁ i hi).1,?_⟩
  rw [variance,mul_sum,mul_sum]
  exact sum_le_sum fun i hi => (h₁ i hi).2.1

theorem charge_nonneg (hg : 0 ≤ g) (hγ : 0 ≤ γ) (V : Edge) (w t : Weights) :
    0 ≤ charge g γ V w t :=
  sum_nonneg fun _ _ => add_nonneg (by positivity) (le_max_right ..)

theorem charge_upper (d : Slope g h γ R δ) (hw : ∀ i ∈ V, |w i| ≤ 1)
    (hc : ∀ i ∈ V, t i = capped h w i) :
    charge g γ V w t ≤ (a0 h γ + a1 h γ)*bump g V w t / h := by
  have hh : 0 < h := by linarith only [d.step]
  have hg := d.pos
  rw [le_div_iff₀ hh,charge,bump,sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨h₀,_,h₂⟩ := increment_bounds hg.le hh.le (hw i hi) (hc i hi)
  have hγ := d.gamma
  have h₁ : h * excess g γ (t i) ≤ a1 h γ * increment g (w i) (t i) := by
    rcases le_total 1 ((1+h)*w i) with he|he
    · have hcap : excess g γ (t i) = 0 := by
        rw [excess,hc i hi,capped,min_eq_left he,one_pow,mul_one,mul_one,
          max_eq_right (sub_nonpos.mpr d.lower)]
      rw [hcap,mul_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hγ.2.le)) h₀
    have hlog : excess g γ (t i) ≤ (1-γ)*g*t i^2 := by
      apply max_le
      · linarith only [log_le_sub_one_of_pos (show 0 < 1+g*t i^2 by positivity)]
      · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2.le) hg.le) (sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left hlog hh.le).trans_eq
    rw [hc i hi,capped,min_eq_right he,a1,increment]
    ring
  unfold cost a0
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hγ.1 hh.le)]

/-- The minimum of a positive affine function times exp(-τ) is at an endpoint. -/
theorem endpoint_min {a b c τ m : ℝ} (hτ : 0 ≤ τ) (hm : τ ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (a*exp (-c)) ((a+b*m)*exp (-(c+m))) ≤ (a+b*τ)*exp (-(c+τ)) := by
  have hp : 0 ≤ a+b*τ := by positivity
  rcases le_total b (a+b*τ) with h|h
  · apply (min_le_right ..).trans
    rw [show -(c+τ) = m-τ + -(c+m) by ring, exp_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (m-τ)) hp,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hm)]
  · apply (min_le_left ..).trans
    rw [show -(c+τ) = -τ + -c by ring, exp_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-τ)) hp,
      mul_le_mul_of_nonneg_right h hτ]

theorem endpoint_right {a b c m : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hb : b ≤ a*(1+m/2)) : (a+b*m)*exp (-(c+m)) ≤ a*exp (-c) := by
  rw [show -c = m + -(c+m) by ring, exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hm) ha,
    mul_le_mul_of_nonneg_right hb hm]

end
end FixT.Trunc
