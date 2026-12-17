module

public import FixT.TruncJoint

/-! Endpoint tests for a smooth function on a real interval, including the
quadratic minorant used on each edge of the high-variance domain. -/

@[expose] public section
open Set Real

namespace FixT.Trunc
noncomputable section

variable {f d e : ℝ → ℝ} {l r x : ℝ}

theorem falling (hd : ∀ x ∈ Icc l r, HasDerivAt f (d x) x) (hf : f r < f l) (hl : l ≤ r) :
    ∃ u ∈ Ioo l r, d u < 0 := by
  have h := lt_of_le_of_ne hl (fun he => hf.ne (congrArg f he.symm))
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f d h
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨u,hu,he.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hf) (sub_pos.mpr h))⟩

theorem rising (hd : ∀ x ∈ Icc l r, HasDerivAt f (d x) x) (hf : f l < f r) (hl : l ≤ r) :
    ∃ u ∈ Ioo l r, 0 < d u := by
  have h := lt_of_le_of_ne hl (fun he => hf.ne (congrArg f he))
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f d h
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨u,hu,(div_pos (sub_pos.mpr hf) (sub_pos.mpr h)).trans_eq he.symm⟩

theorem valley (hd : ∀ x ∈ Icc l r, HasDerivAt f (d x) x)
    (hx : x ∈ Icc l r) (hl : f x < f l) (hr : f x < f r) :
    ∃ u ∈ Icc l r, ∃ v ∈ Icc l r, u < v ∧ d u < 0 ∧ 0 < d v := by
  obtain ⟨u,hu,hu'⟩ := falling (fun x' hx' => hd x' ⟨hx'.1,hx'.2.trans hx.2⟩) hl hx.1
  obtain ⟨v,hv,hv'⟩ := rising (fun x' hx' => hd x' ⟨hx.1.trans hx'.1,hx'.2⟩) hr hx.2
  exact ⟨u,⟨hu.1.le,hu.2.le.trans hx.2⟩,v,⟨hx.1.trans hv.1.le,hv.2.le⟩,
    hu.2.trans hv.1,hu',hv'⟩

theorem above_endpoints (hd : ∀ x ∈ Icc l r, HasDerivAt f (d x) x)
    (he : ∀ x ∈ Icc l r, HasDerivAt d (e x) x)
    (hs : ∀ x ∈ Icc l r, e x ≤ 0) (hx : x ∈ Icc l r) : min (f l) (f r) ≤ f x := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨u,hu,v,hv,huv,hu',hv'⟩ := valley hd hx h₁ h₂
  have hsub : Icc u v ⊆ Icc l r := Icc_subset_Icc hu.1 hv.2
  obtain ⟨t,ht,ht'⟩ := rising (fun x hx => he x (hsub hx)) (hu'.trans hv') huv.le
  exact ht'.not_ge (hs t (hsub (Ioo_subset_Icc_self ht)))

/-- A function starting with nonnegative slope and whose second derivative
cannot change from negative to positive has no strict interior minimum. -/
theorem single_peak (hd : ∀ x ∈ Icc l r, HasDerivAt f (d x) x)
    (he : ∀ x ∈ Icc l r, HasDerivAt d (e x) x) (hl : 0 ≤ d l)
    (hs : ∀ a ∈ Icc l r, ∀ b ∈ Icc a r, 0 < e b → 0 ≤ e a)
    (hx : x ∈ Icc l r) : min (f l) (f r) ≤ f x := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨u,hu,v,hv,huv,hu',hv'⟩ := valley hd hx h₁ h₂
  obtain ⟨t,ht,ht'⟩ := falling
    (fun x hx => he x ⟨hx.1,hx.2.trans hu.2⟩) (hu'.trans_le hl) hu.1
  obtain ⟨w,hw,hw'⟩ := rising
    (fun x hx => he x ((Icc_subset_Icc hu.1 hv.2) hx)) (hu'.trans hv') huv.le
  exact ht'.not_ge (hs t ⟨ht.1.le,ht.2.le.trans hu.2⟩ w
    ⟨(ht.2.trans hw.1).le,hw.2.le.trans hv.2⟩ hw')

theorem quadratic_minorant (hd : ∀ x ∈ Icc 0 1, HasDerivAt f (d x) x)
    (he : ∀ x ∈ Icc 0 1, HasDerivAt d (e x) x)
    (hc : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 a, min (e 0) (e a) ≤ e b)
    {A B C : ℝ} (ha : A ≤ f 0) (hb : B ≤ d 0) (hc₀ : 2*C ≤ e 0)
    (hc₁ : A+B+C ≤ f 1) (hx : x ∈ Icc 0 1) : A+B*x+C*x^2 ≤ f x := by
  let F := fun t => f t - (A+B*t+C*t^2)
  let D := fun t => d t - (B + 2*C*t)
  let E := fun t => e t - 2*C
  have hF (t) (ht : t ∈ Icc 0 1) : HasDerivAt F (D t) t := by
    have h := hasDerivAt_id' t
    convert (hd t ht).sub (((h.const_mul B).const_add A).add ((h.pow 2).const_mul C)) using 1
    unfold D
    norm_num
    ring
  have hD (t) (ht : t ∈ Icc 0 1) : HasDerivAt D (E t) t := by
    convert (he t ht).sub (((hasDerivAt_id' t).const_mul (2*C)).const_add B) using 1
    simp [E]
  have hE (a) (ha : a ∈ Icc 0 1) (b) (hb : b ∈ Icc a 1) (hp : 0 < E b) :
      0 ≤ E a := by
    have hh := hc b ⟨ha.1.trans hb.1,hb.2⟩ a ⟨ha.1,hb.1⟩
    exact sub_nonneg.mpr ((le_min hc₀ (sub_pos.mp hp).le).trans hh)
  have hl : 0 ≤ D 0 := by simpa [D,sub_nonneg]
  have hh := single_peak hF hD hl hE hx
  have hn : 0 ≤ min (F 0) (F 1) := le_min (by simpa [F,sub_nonneg]) (by simpa [F,sub_nonneg])
  exact sub_nonneg.mp (hn.trans hh)

end
end FixT.Trunc
