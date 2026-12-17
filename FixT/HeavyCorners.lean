module

public import FixT.HeavyVariance

/-! Convexity in v and interpolation in the middle mass a. On the upper
edge of the variance range one can interpolate the quadratic directly
using the sign of its extension at a = 1. -/

@[expose] public section
namespace FixT.Heavy.Data
noncomputable section
variable {W : Data} {a v : ℝ}

theorem Good.E_pos (h : W.Good) : 0 ≤ W.E₁ := by
  have hp := h.hg
  have hu := h.hu
  have hh : W.g^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hp.le hu 2
  have hj : W.g^5 ≤ (1/3:ℝ)^5 := pow_le_pow_left₀ hp.le hu 5
  have hk : 0 ≤ 1-W.g^2*(1-W.g)-W.g^5 := by linarith only [hh,hj,pow_nonneg hp.le 3]
  rw [E₁,H,u,eps]
  linarith only [mul_nonneg hk (sq_nonneg W.ρ)]

theorem Good.scale_pos (h : W.Good) : 0 < W.Q*W.R₀*W.Rt :=
  mul_pos (mul_pos (add_pos zero_lt_one h.hg) h.hr₀) h.geom.2.2.1

theorem Good.low_cost (h : W.Good) (ha : W.aL ≤ a) (hb : a ≤ W.aH) :
    0 < W.endTest a W.vL := by
  refine Light.Data.between (F := fun a => W.endTest a W.vL) ha hb h.corners.1
    h.corners.2.2.1 ?_
  have he : (W.aH-W.aL)*W.endTest a W.vL - ((W.aH-a)*W.endTest W.aL W.vL +
      (a-W.aL)*W.endTest W.aH W.vL) =
      W.Q*W.R₀*W.Rt*W.E₁*(W.aH-W.aL)*(a-W.aL)*(W.aH-a) := by
    unfold endTest principal extraCost floorCost charge coef A₂ price
    split <;> ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h.scale_pos.le h.E_pos)
    (sub_nonneg.mpr (ha.trans hb))) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)

def top (W : Data) (a : ℝ) := W.endTest a (W.wH*(1-a))

set_option maxHeartbeats 2400000 in
theorem top_interpolation (W : Data) (a : ℝ) :
    (W.aH-W.aL)*(1-W.aL)*(1-W.aH)*W.top a =
    (W.aH-a)*(1-a)*(1-W.aH)*W.top W.aL +
    (a-W.aL)*(1-a)*(1-W.aL)*W.top W.aH +
    (a-W.aL)*(W.aH-a)*(W.aH-W.aL)*W.extraCost 1 := by
  unfold top endTest principal extraCost floorCost charge coef A₂ price
  split <;> ring

theorem Good.high_cost (h : W.Good) (ha : W.aL ≤ a) (hb : a ≤ W.aH) :
    0 < W.endTest a (W.wH*(1-a)) := by
  have ht : W.aH < 1 := by unfold aH;split <;> norm_num
  have ha₀ : W.aL < W.aH := by unfold aL aH;split <;> linarith [h.hu]
  have hp := sub_pos.mpr ht
  have hq := sub_pos.mpr (ha₀.trans ht)
  have hr := sub_pos.mpr ha₀
  have hh := sub_pos.mpr (hb.trans_lt ht)
  obtain ⟨_,hl,_,hu,he⟩ := h.corners
  change 0 < W.top W.aL at hl
  change 0 < W.top W.aH at hu
  rcases ha.eq_or_lt with heq|ha'
  · rw [← heq];exact hl
  have hx := sub_pos.mpr ha'
  have hy := sub_nonneg.mpr hb
  apply pos_of_mul_pos_right (a := (W.aH-W.aL)*(1-W.aL)*(1-W.aH)) _ (by positivity)
  change 0 < _ * W.top a
  rw [top_interpolation]
  positivity

theorem Good.cost (h : W.Good) (ha : W.aL ≤ a) (hb : a ≤ W.aH)
    (hv : W.vL ≤ v) (hv' : v ≤ W.wH*(1-a)) : 0 < W.endTest a v := by
  let w := W.wH*(1-a)
  have h₀ : v ≤ w := hv'
  refine Light.Data.between (F := W.endTest a) hv h₀ (h.low_cost ha hb) (h.high_cost ha hb) ?_
  have hh := mul_nonneg (mul_nonneg (sq_nonneg W.δ) h.scale_pos.le) (mul_nonneg
    (sub_nonneg.mpr (hv.trans h₀)) (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h₀)))
  unfold endTest principal
  linarith only [hh]

theorem Good.negative (h : W.Good) (ha : W.aL ≤ a) (hb : a ≤ W.aH)
    (hv : W.vL ≤ v) (hv' : v ≤ W.wH*(1-a)) :
    W.principal a v + W.params.M*a + W.G*(W.floorCost a / W.Q) < 0 := by
  have he := h.cost ha hb hv hv'
  have hq : 0 < W.Q := add_pos zero_lt_one h.hg
  have hr := h.hr₀
  have ht := h.geom.2.2.1
  rw [Quartic.Params.M,h.m_eq,W.R₀_eq,G]
  field_simp
  unfold endTest extraCost at he
  linarith only [he]

end
end FixT.Heavy.Data
