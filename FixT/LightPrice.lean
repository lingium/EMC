module

public import FixT.LightCorner

/-! Scalar majorants for individual rates. The negative rate is affine in
the size of the jump after its two component proportions are fixed. -/

@[expose] public section
namespace FixT.Light
noncomputable section
open Data

variable {s : ℕ} {W : Data} {a m w r : ℝ}

theorem Data.Good.lam_pos (h : W.Good) : 0 < W.lam := by
  have := h.g_pos
  unfold lam
  positivity

theorem Data.Good.zeta_pos (h : W.Good) : 0 < W.ζ := by
  unfold ζ; linarith [h.g_pos]

theorem cut_bounds (hs : 3 ≤ s) :
    let W := input s
    0 ≤ W.cut ∧ W.cut ≤ W.lam ∧ W.cut*W.ζ ≤ W.L := by
  have h := good hs
  have hl := h.pr.1
  have hz := h.zeta_pos
  dsimp only [cut]
  split
  · exact ⟨le_min h.lam_pos.le (div_nonneg hl.le hz.le),min_le_left ..,
      (le_div_iff₀ hz).mp (min_le_right ..)⟩
  · rename_i hx
    have hh : 4 ≤ s := by
      have hne : s ≠ 3 := fun he => hx (by simp [input,he])
      omega
    exact ⟨h.lam_pos.le,le_rfl,(sub_pos.mp (checked hh).2.2.1).le⟩

def Data.basic (W : Data) (w : ℝ) :=
  2*W.δ*W.u*(W.Q+W.β)*w + W.δ^2*W.b₂*w^2

theorem basic_positive (hs : 3 ≤ s) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (input s).basic w ≤ (input s).kP+(input s).L*w := by
  let W := input s
  have h₁ : W.small = true ↔ s = 3 := by simp [W,input]
  change W.basic w ≤ W.kP+W.L*w
  rw [basic,kP,L]
  split
  · rename_i hh
    have h₂ : W.b₂ < 0 := by rw [h₁] at hh; subst s; norm_num [W,input,b₂,p]
    linarith only [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg W.δ) h₂.le) (sq_nonneg (w-7/10))]
  · rename_i hh
    have hu : W.g ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 4 ≤ s by rw [h₁] at hh;omega))
    have h₂ : 0 ≤ W.b₂ := by unfold b₂; nlinarith
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg W.δ) h₂) (mul_nonneg hw (sub_nonneg.mpr hw'))]

theorem basic_negative (hs : 3 ≤ s) (hm : 0 ≤ m) (hm' : m ≤ 1/4) :
    (input s).basic (-m) ≤ (input s).kN-(input s).N*m := by
  let W := input s
  have h₁ : W.small = true ↔ s = 3 := by simp [W,input]
  change W.basic (-m) ≤ W.kN-W.N*m
  rw [basic,kN,N]
  split
  · rename_i hh
    have h₂ : W.b₂ < 0 := by rw [h₁] at hh; subst s; norm_num [W,input,b₂,p]
    linarith only [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg W.δ) h₂.le) (sq_nonneg (m-1/4))]
  · rename_i hh
    have hu : W.g ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 4 ≤ s by rw [h₁] at hh;omega))
    have h₂ : 0 ≤ W.b₂ := by unfold b₂; nlinarith
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg W.δ) h₂) (mul_nonneg hm (sub_nonneg.mpr hm'))]

theorem positive_bound (hs : 3 ≤ s) {U a Γ : ℝ} (hw : 0 ≤ w) (hwU : w ≤ U) (hu : U ≤ 1)
    (hΓ : max 0 ((input s).ξ*a-(input s).ζ*(U-w)) ≤ Γ) :
    let W := input s
    W.basic w-W.lam*Γ ≤ W.kP+W.L*U-W.ξ*W.cut*a := by
  obtain ⟨hc,hl,hz⟩ := cut_bounds hs
  have h₀ := (le_max_left ..).trans hΓ
  have h₁ := (le_max_right ..).trans hΓ
  dsimp only
  linarith only [basic_positive hs hw (hwU.trans hu),
    mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_right hl h₀,
    mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hwU)]

theorem chi_bound (hs : 3 ≤ s) : chiMax s ≤ (input s).χ := by
  rcases hs.eq_or_lt with hs | hs
  · subst s; norm_num [χ,input,chiMax,p,odds,x,q,max_def]
  have hh : (input s).χ = 7/25*p s := by simp [χ,input,show s ≠ 3 by omega]
  rw [hh,chiMax]
  have ht : 3 ≤ s := by omega
  have hg := (probs ht).1
  refine max_le ?_ (by linarith)
  have h₁ := (LogComparison.simple_ranges hs).2.2.2.2.2.2
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+p s)).mp
  linarith only [mul_le_mul_of_nonneg_right h₁.le hg.le,
    congrArg (fun a => a*p s*odds s) (p_mul ht)]

end
end FixT.Light
