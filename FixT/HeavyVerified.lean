module

public import FixT.HeavyFour

/-! Interpolation between the endpoints in B.6. -/

@[expose] public section
namespace FixT.Heavy
noncomputable section
namespace Data
variable {W : Data} {a : ℝ}

theorem low_many (hs : W.small = false) (hl : 0 < W.lam) (hu : 0 < W.u) (hq : 0 < W.Q)
    (h : W.lowGap a) :
    W.kP+W.sM+W.L*W.Z a ≤ W.price a ∧ W.kP+W.L*W.cut+W.sM*W.Z a/W.cut ≤ W.price a := by
  obtain ⟨h₁,h₂⟩ := h
  have hm : 0 < W.sM := by simp [sM,hs]
  rw [Z,cut,kP]
  simp only [hs,Bool.false_eq_true,ite_false,zero_add]
  constructor
  · rw [← le_sub_iff_add_le',← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h₁]
  · rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num),← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_pos hm h₂]

theorem low_range (hs : W.small = false) (hl : 0 < W.lam) (hu : 0 < W.u) (hq : 0 < W.Q)
    (h₀ : W.lowGap W.aL) (h₁ : W.lowGap W.aH) (ha : W.aL ≤ a) (hb : a ≤ W.aH) :
    W.kP+W.sM+W.L*W.Z a ≤ W.price a ∧ W.kP+W.L*W.cut+W.sM*W.Z a/W.cut ≤ W.price a := by
  rcases le_total 0 W.dp with h|h
  · have hh : W.price W.aL ≤ W.price a := by unfold price;gcongr
    have he : W.Z a = W.Z W.aL := by simp [Z,hs]
    rw [he]
    exact (low_many hs hl hu hq h₀).imp (·.trans hh) (·.trans hh)
  · have hh : W.price W.aH ≤ W.price a := by unfold price;linarith only [mul_le_mul_of_nonpos_left hb h]
    have he : W.Z a = W.Z W.aH := by simp [Z,hs]
    rw [he]
    exact (low_many hs hl hu hq h₁).imp (·.trans hh) (·.trans hh)

theorem room_mono (h : W.negTests) : Monotone W.room := by
  intro a b hab
  have hh := mul_nonneg h.2.1.le (sub_nonneg.mpr hab)
  unfold rs at hh
  unfold room price offset A₂
  linarith only [hh]

theorem priceC (h : W.posTests) (hl : 0 < W.lam) (hq : 0 < W.Q) (he : 0 ≤ W.eps)
    (hA : 0 < W.A) (ha : W.aL ≤ a) (hb : a ≤ W.aH) : 0 ≤ W.posGap a W.cut := by
  obtain ⟨_,_,_,h₁,h₂,_⟩ := h
  apply le_of_lt
  apply Light.Data.between (F := fun x => W.posGap x W.cut) ha hb h₁ h₂
  have h₃ := mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (ha.trans hb)))
  dsimp only [posGap,U,price]
  linarith only [mul_nonneg (show 0 ≤ W.lam*W.A*W.Q*W.eps by positivity) h₃]

set_option maxHeartbeats 900000 in
theorem priceD (h : W.posTests) (ha : W.aL ≤ a) (hb : a ≤ W.aH) : 0 ≤ W.endGap a := by
  obtain ⟨_,_,_,_,_,h₁,h₂,h₃⟩ := h
  rcases ha.eq_or_lt with he|he
  · rw [← he]; exact h₁.le
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (sub_pos.mpr (he.trans_le hb)))).mp
  rw [mul_zero]
  have ht : (W.aH-W.aL)^2*W.endGap a =
      (W.aH-a)^2*W.endGap W.aL + (a-W.aL)^2*W.endGap W.aH +
      (a-W.aL)*(W.aH-a)*(4*W.endGap W.avg-W.endGap W.aL-W.endGap W.aH) := by
    unfold endGap posGap avg U price
    ring
  rw [ht]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h₁.le)
    (mul_nonneg (sq_nonneg _) h₂.le))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) h₃.le)

end Data

variable {s : ℕ}

theorem checked (hs : 3 ≤ s) : (input s).Checked := by
  let W := input s
  obtain ⟨_,hn,hp,_⟩ := tests hs
  change W.negTests at hn
  change W.posTests at hp
  have hg : 0 < W.g := (probs hs).1
  have hg' : W.g ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hu : 0 < W.u := by rw [Data.u];linarith
  have hA : 0 < W.A := by unfold Data.A Data.H; positivity
  have hE : 0 ≤ W.eps := mul_nonneg hg.le (rho_pos hs).le
  have hQ : 0 < W.Q := add_pos zero_lt_one hg
  have hd : 0 < W.δ := by unfold Data.δ;split <;> positivity
  have hl : 0 < W.lam := by
    unfold Data.lam
    split
    · norm_num
    nlinarith
  have hm (a) (ha : W.aL ≤ a) (hb : a ≤ W.aH) :
      W.kP+W.sM+W.L*W.Z a ≤ W.price a ∧ W.kP+W.L*W.cut+W.sM*W.Z a/W.cut ≤ W.price a := by
    rcases hs.eq_or_lt with he | he
    · subst s; exact low_four a
    obtain ⟨_,_,_,h₁,h₂,_⟩ := many_tests he
    exact Data.low_range (by simp [W,input,show s ≠ 3 by omega]) hl hu hQ h₁ h₂ ha hb
  have hsmall : W.small = true → W.sM ≤ W.lam*W.u*W.g := by
    simp only [W,input,decide_eq_true_eq]
    intro he
    subst s; norm_num [Data.sM, Data.lam, Data.u,p]
  obtain ⟨hj,_,h₁,h₂,h₃,h₄,h₅⟩ := hn
  refine ⟨hp.1,hp.2.1,hd,hl,by unfold Data.r;split <;> norm_num,
    by unfold Data.sM;split <;> norm_num,by unfold Data.eta;split <;> norm_num,
    by unfold Data.cut;split <;> norm_num,hsmall,(sub_pos.mp hp.2.2.1).le,
    fun a h k => (hm a h k).1,fun a h k => (hm a h k).2,fun _ => Data.priceC hp hl hQ hE hA,
    fun _ => Data.priceD hp,Data.room_mono (tests hs).2.1,(sub_pos.mp h₃).le,hj,
    (sub_pos.mp h₁).le,?_,?_,(sub_pos.mp h₅).le⟩
  · change W.C*W.I 4-W.CJ 4/5 ≤ W.C*W.room 0
    linarith only [h₂]
  · change W.C*W.I 1-W.CJ 1/5 ≤ W.C*W.room 0
    linarith only [h₄]

end
end FixT.Heavy
