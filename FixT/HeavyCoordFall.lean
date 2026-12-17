module

public import FixT.HeavyCoordScalar

/-! The normalized second jump is η/w. The two comparisons meet when
C times this quantity is one fifth. -/

@[expose] public section
namespace FixT.Heavy.Data
noncomputable section
variable {W : Data} {a w e : ℝ}

theorem Bp_pos (h : W.Regular) (H : W.Checked) : 0 < W.Bp :=
  mul_pos (mul_pos H.lam (zero_lt_one.trans_le H.r)) h.d_pos

theorem Dp_pos (h : W.Regular) (H : W.Checked) : 0 < W.Dp :=
  mul_pos (Bp_pos h H) h.d_pos

theorem extra (h : W.Regular) (H : W.Checked) (he : W.Q*(W.C*e) ≤ 1) :
    W.Np ≤ W.N+W.Bp*W.g*W.Q*(1-1*W.C*e)^2/(4*1) := by
  have hg := h.g
  have h₁ : W.g ≤ W.Q*(1-W.C*e) := by linarith only [he,show W.Q = 1+W.g from rfl]
  have hh := pow_le_pow_left₀ hg.le h₁ 2
  have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg
    (mul_nonneg (mul_nonneg H.lam.le (zero_le_one.trans H.r)) h.u.le) hg.le)
  have hd : W.d = W.u*W.Q := by unfold d u Q;ring
  unfold Np Bp
  rw [hd]
  linarith only [hh']

theorem endpoint (H : W.Checked) :
    (W.I 1-W.CJ 1*e)*e+(W.Dp*W.C*e-W.Np)*W.eta ≤ W.room W.aHat*e := by
  apply le_of_mul_le_mul_left _ H.cj
  linarith only [H.neg₃,sq_nonneg (2*W.CJ 1*e-(W.I 1+W.Dp*W.C*W.eta-W.room W.aHat))]

theorem interpolate (H : W.Checked) (hw : 0 ≤ w) (hw' : e*w ≤ W.eta)
    (ha : W.aHat*(e*w) ≤ a*W.eta)
    (h₀ : W.I 1-W.CJ 1*e ≤ W.room 0) :
    W.I 1-W.CJ 1*e+(W.Dp*W.C*e-W.Np)*w ≤ W.room a := by
  apply le_trans _ (H.room_mono ((div_le_iff₀ H.eta).mpr ha))
  have hh : W.room (W.aHat*(e*w)/W.eta)*W.eta =
      W.room 0*(W.eta-e*w)+W.room W.aHat*(e*w) := by
    have hp := H.eta
    unfold room price offset A₂
    field_simp
    ring
  apply le_of_mul_le_mul_right _ H.eta
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hw'),
    mul_le_mul_of_nonneg_right (endpoint (e := e) H) hw]

theorem four_bound (h : W.Regular) (H : W.Checked) (hw : 0 ≤ w)
    (he : 0 ≤ e) (he' : W.C*e ≤ 1/5) (ha : 0 ≤ a) : W.negCost 4 w e ≤ W.room a := by
  have h₀ : W.I 4-W.CJ 4*e ≤ W.room 0 := by
    linarith only [mul_le_mul_of_nonneg_right H.neg₀ (sub_nonneg.mpr he'),
      mul_le_mul_of_nonneg_right H.neg₁ he]
  have hc := mul_le_mul_of_nonneg_left he' (Dp_pos h H).le
  have hd : W.Dp*W.C*e-W.N-W.Bp*W.g*W.Q*(1-4*W.C*e)^2/(4*4) ≤ 0 := by
    have := Bp_pos h H
    have := h.g
    have := h.Q
    exact sub_nonpos.mpr ((show W.Dp*W.C*e-W.N ≤ 0 by linarith only [hc,H.slope]).trans
      (by positivity))
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hd hw)).trans
    (h₀.trans (H.room_mono ha))

theorem one_bound (h : W.Regular) (H : W.Checked) (hw : 0 ≤ w)
    (he : 1/5 ≤ W.C*e) (hu : 0 < w → W.Q*(W.C*e) ≤ 1)
    (ha : 0 ≤ a) (hw' : e*w ≤ W.eta) (ha' : W.aHat*(e*w) ≤ a*W.eta) :
    W.negCost 1 w e ≤ W.room a := by
  have h₀ : W.I 1-W.CJ 1*e ≤ W.room 0 := by
    apply le_of_mul_le_mul_left _ h.C
    linarith only [H.neg₂,mul_le_mul_of_nonneg_left he H.cj.le]
  rcases hw.eq_or_lt with hh|hh
  · rw [negCost,← hh,mul_zero,add_zero]
    exact h₀.trans (H.room_mono ha)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [extra h H (hu hh)]) hw)) (interpolate H hw hw' ha' h₀)

end
end FixT.Heavy.Data
