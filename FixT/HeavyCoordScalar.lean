module

public import FixT.HeavyChecks

/-! Linear envelopes for the two signs and scalar interpolation at the cut. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube
namespace FixT.Heavy
noncomputable section

namespace Data
variable (W : Data)

def up (w : ℝ) :=
  2*W.δ*W.u*(W.Q+W.β)*w + W.δ^2*W.b₂*w^2

def down (w : ℝ) :=
  -2*W.δ*W.u*W.r^2*(W.Q+W.r*W.β)*w + W.δ^2*W.r^4*W.b₂*w^2

def cap (d : ℝ) := if W.small then min d (W.g/W.Q^2)
  else (W.sM+W.lam*W.u*W.g)^2/(4*W.sM*W.lam*W.u*W.Q^2)

def cost (w a b : ℝ) :=
  (W.ξ-W.A*(w))*(W.Q*a-W.g*b)-W.Δ*W.Q*(w*W.R-W.C*b)

def negCost (r w e : ℝ) :=
  W.I r-W.CJ r*e+(W.Dp*W.C*e-W.N-W.Bp*W.g*W.Q*(1-r*W.C*e)^2/(4*r))*w

structure Regular : Prop where
  g : 0 < W.g
  g₁ : W.g ≤ 1/3
  C : 0 < W.C
  small : W.small = true → W.b₂ ≤ 0
  large : W.small = false → 0 ≤ W.b₂

variable {W : Data} {a w d e l : ℝ}

theorem Regular.u (h : W.Regular) : 0 < W.u := by unfold Data.u;linarith [h.g₁]
theorem Regular.Q (h : W.Regular) : 0 < W.Q := add_pos zero_lt_one h.g
theorem Regular.d_pos (h : W.Regular) : 0 < W.d := by unfold Data.d;nlinarith [h.g,h.g₁]
theorem Regular.A (h : W.Regular) : 0 < W.A :=
  add_pos zero_lt_one (div_pos (mul_pos h.g h.u) (by norm_num))

theorem up_bound (h : W.Regular) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    W.up w ≤ W.kP+W.L*w := by
  unfold up L kP
  cases hc : W.small
  · simp only [Bool.false_eq_true,ite_false]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg W.δ) (h.large hc))
      (mul_nonneg hw (sub_nonneg.mpr hw'))]
  simp only [ite_true]
  linarith only [mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg W.δ) (h.small hc)) (sq_nonneg (w-7/10))]

theorem down_bound (h : W.Regular) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    W.down w ≤ W.kN-W.N*w := by
  unfold down N kN
  cases hc : W.small
  · simp only [Bool.false_eq_true,ite_false]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg W.δ) (by positivity :
      0 ≤ W.r^4)) (h.large hc)) (mul_nonneg hw (sub_nonneg.mpr hw'))]
  simp only [ite_true]
  linarith only [mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg W.δ) (by positivity :
      0 ≤ W.r^4)) (h.small hc)) (sq_nonneg (w-3/10))]

theorem cap_bound (h : W.Regular) (H : W.Checked) (hd : d ≤ e)
    (hl : 0 ≤ l) (he : W.u*e*(W.Q^2*e-W.g) ≤ l) :
    W.sM*d-W.lam*l ≤ W.sM*W.cap d := by
  have hm := H.sM
  have hu := h.u
  have hQ := h.Q
  have hL := H.lam
  have hg := h.g
  have hh := mul_le_mul_of_nonneg_left hd hm.le
  have h₁ := mul_le_mul_of_nonneg_left he hL.le
  have h₂ : W.sM*d-W.lam*l ≤ W.sM*d := sub_le_self _ (mul_nonneg hL.le hl)
  rw [cap]
  split
  · rename_i hs
    rw [mul_min_of_nonneg _ _ hm.le]
    refine le_min h₂ ?_
    rcases le_total e (W.g/W.Q^2) with he'|he'
    · exact h₂.trans (mul_le_mul_of_nonneg_left (hd.trans he') hm.le)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hb := (div_le_iff₀ (by positivity : 0 < W.Q^2)).mp he'
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg W.Q),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg W.Q),
      mul_nonneg (sub_nonneg.mpr (H.small hs)) (sub_nonneg.mpr hb),
      mul_nonneg (mul_pos hL hu).le (sq_nonneg (e*W.Q^2-W.g))]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh₁ := sub_le_sub hh h₁
  linarith only [mul_le_mul_of_nonneg_right hh₁ (by positivity :
      0 ≤ 4*W.sM*W.lam*W.u*W.Q^2),
    mul_nonneg hm.le (sq_nonneg (W.sM+W.lam*W.u*W.g-2*W.lam*W.u*W.Q^2*e))]

theorem cap_le {b : ℝ} (hb : W.aL ≤ b) :
    W.cap (a-b) ≤ W.Z a := by
  unfold cap Z
  split
  · exact min_le_min (sub_le_sub le_rfl hb) le_rfl
  exact le_rfl

theorem Z_nonneg (h : W.Regular) (H : W.Checked) (ha : W.aL ≤ a) :
    0 ≤ W.Z a := by
  have hl := H.lam
  have hm := H.sM
  have hu := h.u
  have hg := h.g
  have hQ := h.Q
  unfold Z
  split
  · exact le_min (sub_nonneg.mpr ha) (by positivity)
  positivity

theorem small_weight (h : W.Regular) (H : W.Checked)
    (ha : W.aL ≤ a) (ha' : a ≤ W.aH) {v : ℝ} (hw' : w ≤ W.cut)
    (h₁ : v ≤ W.kP+W.L*w+W.sM)
    (h₂ : w*(v-W.kP-W.L*w) ≤ W.sM*W.Z a) : v ≤ W.price a := by
  have hz := Z_nonneg h H ha
  have hp := H.posA a ha ha'
  rcases le_or_gt w (W.Z a) with h₀|h₀
  · linarith only [h₁,hp,mul_le_mul_of_nonneg_left h₀ H.L.le]
  have hq := H.posB a ha ha'
  have hh := (div_le_iff₀ H.cut).mp (le_sub_iff_add_le'.mpr hq)
  by_contra! hv
  have hpos := mul_lt_mul_of_pos_right hv (hz.trans_lt h₀)
  have ha₂ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₀.le)
  have hp₁ := sub_pos.mpr h₀
  have hr : 0 < W.cut-W.Z a := by linarith only [h₀,hw']
  have hb := mul_le_mul_of_nonneg_right hp hz
  have hc := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hw')
  have hd := mul_lt_mul_of_pos_right hpos hr
  linarith only [hc,ha₂,hd,mul_le_mul_of_nonneg_right h₂ hr.le,
    mul_nonneg H.L.le (mul_nonneg (mul_nonneg hp₁.le (sub_nonneg.mpr hw')) hr.le)]

theorem large_weight (h : W.Regular) (H : W.Checked) (ha : W.aL ≤ a) (ha' : a ≤ W.aH)
    (hw : W.cut ≤ w) {b v : ℝ} (hb : W.aL ≤ b) (hb' : b ≤ W.U a-w)
    (h₁ : W.Q*(w*(v-W.kP-W.L*w)-W.sM*(a-b)) + W.lam*W.cost (W.U a-w) a b ≤ 0) :
    v ≤ W.price a := by
  let x := W.U a-W.aL
  have hw' : w ≤ x := by unfold x;linarith
  have h₀ : 0 ≤ W.posGap a w := by
    have hl := H.posC a ha ha'
    have hr : 0 ≤ W.posGap a x := H.posD a ha ha'
    rcases (hw.trans hw').eq_or_lt with he|he
    · rwa [le_antisymm hw (by linarith : w ≤ W.cut)] at hl
    have hp := mul_nonneg h.Q.le H.L.le
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    unfold posGap at hl hr ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr hw') hl,mul_nonneg (sub_nonneg.mpr hw) hr,
      mul_nonneg hp (mul_nonneg (mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hw'))
        (sub_nonneg.mpr he.le))]
  have hh := mul_le_mul_of_nonneg_right H.sup (sub_nonneg.mpr hb)
  have hd := mul_nonneg (mul_nonneg (mul_nonneg H.lam.le h.g.le) h.A.le)
    (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hb.trans hb')))
  unfold posGap at h₀
  unfold cost at h₁
  apply le_of_mul_le_mul_left _ (mul_pos h.Q (H.cut.trans_le hw))
  linarith only [h₀,h₁,hh,hd]

end Data

theorem regular {s : ℕ} (hs : 3 ≤ s) : (input s).Regular := by
  have hg : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  refine ⟨(probs hs).1,hg,odds_pos hs,?_,?_⟩
  · simp only [input,decide_eq_true_eq]
    intro he
    subst s
    norm_num [Data.b₂,p]
  simp only [input,decide_eq_false_iff_not]
  intro he
  have h₁ : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 4 ≤ s by omega))
  change 0 ≤ 1-4*p s+p s^2
  linarith only [h₁,sq_nonneg (p s)]

end
end FixT.Heavy
