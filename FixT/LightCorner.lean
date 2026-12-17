module

public import FixT.LightValid

/-! Interpolate the four strict rational comparisons over the full box. -/

@[expose] public section
namespace FixT.Light.Data
noncomputable section
variable {W : Data} {a w : ℝ}

theorem between {x y t : ℝ} {F : ℝ → ℝ} (h : x ≤ t) (h' : t ≤ y)
    (hx : 0 < F x) (hy : 0 < F y)
    (hs : (y-t)*F x + (t-x)*F y ≤ (y-x)*F t) : 0 < F t := by
  rcases h.eq_or_lt with he | he
  · rwa [← he]
  exact pos_of_mul_pos_right
    ((add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h') hx.le)
      (mul_pos (sub_pos.mpr he) hy)).trans_le hs) (sub_nonneg.mpr (h.trans h'))

theorem inv_convex {x y t : ℝ} (hx : 0 < x) (h : x ≤ t) (h' : t ≤ y) :
    (y-t)*(1/x) + (t-x)*(1/y) ≥ (y-x)*(1/t) := by
  have ht := hx.trans_le h
  have hy := ht.trans_le h'
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (h.trans h')))]

theorem Good.box_height (_h : W.Good) : 1/10 ≤ W.ah ∧ W.ah < 1 := by
  unfold ah; split <;> norm_num

theorem Good.along_a (h : W.Good) (w : ℝ) (hl : 1/10 ≤ a) (hu : a ≤ W.ah)
    (h₀ : 0 < W.corner (1/10) w) (h₁ : 0 < W.corner W.ah w) : 0 < W.corner a w := by
  have hp : 0 < a := by linarith
  have hq := h.box_height.2
  have hi := inv_convex (by norm_num : (0:ℝ) < 1/10) hl hu
  have hj := inv_convex (sub_pos.mpr hq) (sub_le_sub_left hu 1) (sub_le_sub_left hl 1)
  have he (x : ℝ) (hx : x < 1) : W.l*W.h₀^2*x/(1-x) = W.l*W.h₀^2*(1/(1-x)-1) := by
    have ht := sub_pos.mpr hx
    field_simp
    ring
  have hf (x : ℝ) : W.D*(W.g*W.Q)^2/(400*x) = W.D*(W.g*W.Q)^2/400*(1/x) := by ring
  have hD : 0 ≤ W.D := by unfold D; linarith [h.g_le]
  have hs := h.geom.2.2.2.1
  have hm := h.l_pos
  have hi' := mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ W.R₀*(W.D*(W.g*W.Q)^2/400))
  have hj' := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ W.l*W.h₀^2)
  refine between (F := fun t => W.corner t w) hl hu h₀ h₁ ?_
  dsimp only [corner,score,constant,coefficient,price]
  rw [he (1/10) (by norm_num),he W.ah hq,he a (hu.trans_lt hq),hf,hf,hf]
  simp only [div_eq_mul_inv,one_mul] at hi' hj' ⊢
  linarith only [hi',hj']

theorem Good.all_corners (h : W.Good) (hl : 1/10 ≤ a) (hu : a ≤ W.ah)
    (hw : 0 ≤ w) (hw' : w ≤ W.V) : 0 < W.corner a w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.corners
  refine between (F := W.corner a) hw hw' (h.along_a _ hl hu h₁ h₃)
    (h.along_a _ hl hu h₂ h₄) (le_of_eq ?_)
  unfold corner score
  ring

theorem Good.negative (h : W.Good) (hl : 1/10 ≤ a) (hu : a ≤ W.ah)
    (hw : 0 ≤ w) (hw' : w ≤ W.V) :
    W.score a w + W.params.M*a/(1-a) < 0 := by
  have hr := h.geom.2.2.2.1
  have he := h.all_corners hl hu hw hw'
  have hid : W.params.M * W.R₀ = W.l*W.h₀^2 := by
    rw [Quartic.Params.M, W.m_eq h.l_pos h.inv, ← W.low_radius h.l_pos]
    have := h.low_rad
    field_simp
  apply (mul_lt_mul_iff_right₀ hr).mp
  unfold corner at he
  rw [mul_zero]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,congrArg (fun v => v*a*(1-a)⁻¹) hid]

end
end FixT.Light.Data
