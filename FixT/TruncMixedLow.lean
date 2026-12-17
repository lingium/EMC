module

public import FixT.TruncMixedRows

/-! A single chord comparison eliminates the low variance range for s ≥ 7. -/

@[expose] public section
open Real Set
namespace FixT.Trunc.Many
noncomputable section

variable {a y n : ℝ} {s : ℕ}

theorem g_pos (hs : 7 ≤ s) : 0 < (data s).g := (g_range hs).1

theorem blend_bound (hs : 7 ≤ s) :
    0 < (data s).h ∧ (data s).h ≤ 1/2 ∧
    0 < (data s).c ∧ (data s).c*(1-(data s).g^2) ≤ baseMass s := by
  obtain ⟨hg,hu⟩ := g_range hs
  have hh : 0 < 1+121/100*p s := by positivity
  have hr : (data s).h =
      (2/5)*(11/5)*(1-11/10*((1-29/20*p s)*(2/5)))/(1+121/100*p s) := by
    simp only [Mix.h,Mix.α,Mix.ω,Mix.f,Mix.l,data]
    ring
  have hs' : 3 ≤ s := by omega
  have hb := (LogComparison.group_pos hs').2
  rw [hr]
  refine ⟨div_pos (by linarith) hh,(div_le_iff₀ hh).mpr (by linarith),c_pos hs',?_⟩
  change (1-x s)*(1-p s^2) ≤ _
  rw [mul_comm]
  exact (deficit_ratio hs).1.trans (mul_le_of_le_one_left hb.le (many_unit hs).2.1)

theorem mass_factor (hs : 7 ≤ s) : (data s).bi = (baseMass s)⁻¹ := by
  have hm := (LogComparison.group_pos (by omega : 3 ≤ s))
  have he : (data s).ρ = rho s := (rho_eq hs).symm
  have hc : 1-(data s).ε = baseMass s*(1+odds s) := by
    rw [Mix.ε,he]
    change 1-p s*rho s = _
    rw [rho,mul_div_cancel₀ _ (g_range hs).1.ne']
    ring
  rw [Mix.bi,hc,show (data s).C = odds s by rfl]
  have hp := hm.1
  have hb := hm.2
  field_simp

theorem coeff_nonneg (hs : 7 ≤ s) (a : ℝ) (ha : 0 ≤ a) : 0 ≤ (data s).L a := by
  let P := data s
  have hg := g_pos hs
  have hu : (data s).g ≤ 1/7 := (g_range hs).2
  have hc : 0 < (data s).C := (many_odds hs).1
  have h₁ : 0 ≤ 1-(data s).g*(data s).g := by nlinarith
  unfold Mix.L Mix.ci
  positivity

private theorem bound_low_point {P : Mix} (ha : lowCheck P a y > 0)
    (hy : y ≤ 31/50) :
    P.raw y (43/100) a P.n < (y+43/100)^2*exp (-y) := by
  have hp : 0 < den (-y/2)^2 := sq_pos_of_pos (den_pos _)
  have he : expLo 2 (-y) ≤ exp (-y) :=
    (exp_lower (by decide) (by norm_num;linarith)).2
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [expLo,Nat.cast_ofNat,div_pow,← mul_div_assoc,lt_div_iff₀ hp,add_comm y]
  exact sub_pos.mp ha

theorem low_corner (hs : 7 ≤ s) (ha : a = 0 ∨ a = 1/10) (hy : y = 0 ∨ y = 31/50) :
    (data s).raw y (43/100) a (data s).n < (y+43/100)^2*exp (-y) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := certify_low hs
  rcases ha with rfl|rfl <;> rcases hy with rfl|rfl
  · rw [Mix.low_factor,zero_add,neg_zero,exp_zero,mul_one]
    linarith only [mul_neg_of_pos_of_neg (g_pos hs) (neg_pos.mp h₁)]
  · exact bound_low_point h₂ le_rfl
  · exact bound_low_point h₃ (by norm_num)
  exact bound_low_point h₄ le_rfl

private theorem peak_lower (hy : 0 ≤ y) (hy' : y ≤ 31/50) :
    let f := fun t : ℝ => (t+43/100)^2*exp (-t)
    (1-y/(31/50))*f 0 + y/(31/50)*f (31/50) ≤ f y := by
  intro f
  let k := (f (31/50)-f 0)/(31/50)
  let g := fun t => f t - k*t
  let d := fun t : ℝ => ((t+43/100)*(2-t-43/100))*exp (-t)-k
  let e := fun t : ℝ => ((t+43/100)^2-4*(t+43/100)+2)*exp (-t)
  have hd (x) (_ : x ∈ Icc (0:ℝ) (31/50)) : HasDerivAt g (d x) x := by
    have h := hasDerivAt_id' x
    convert ((((h.add_const (43/100)).pow 2).mul h.neg.exp).sub (h.const_mul k)) using 1
    unfold d
    norm_num
    ring
  have he (x) (_ : x ∈ Icc (0:ℝ) (31/50)) : HasDerivAt d (e x) x := by
    have h := hasDerivAt_id' x
    have h₁ := (h.add_const (43/100)).mul ((h.const_sub 2).sub_const (43/100))
    convert (h₁.mul h.neg.exp).sub_const k using 1
    unfold e
    norm_num
    ring
  have h₁ : 0 ≤ d 0 := by
    have hh := exp_upper (by decide : 0 < 2) (show (-(31/50) : ℝ) ≤ ↑(2 : ℕ) by norm_num)
    norm_num [expLo,num,den] at hh
    unfold d k f
    norm_num
    linarith
  have h₂ (a) (ha : a ∈ Icc (0:ℝ) (31/50)) (b) (hb : b ∈ Icc a (31/50)) (hp : 0 < e b) :
      0 ≤ e a := by
    unfold e at *
    apply mul_nonneg _ (exp_pos _).le
    have hh := pos_of_mul_pos_left hp (exp_pos _).le
    linarith only [hh,hb.1,mul_nonneg (sub_nonneg.mpr hb.1)
      (show 0 ≤ 3-a-b by linarith [ha.2,hb.2])]
  have hh := single_peak hd he h₁ h₂ ⟨hy,hy'⟩
  rw [show g (31/50) = g 0 by unfold g k;ring,min_self] at hh
  unfold g k at hh
  linarith only [hh]

theorem low_compare (hs : 7 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hy : 0 ≤ y) (hy' : y ≤ 31/50) (hn : n ≤ negMax (p s)) :
    (data s).raw y (43/100) a n < (y+43/100)^2 * exp (-y) := by
  let P := data s
  have h₁ (m) (hm : m = 0 ∨ m = 1/10) :
      P.raw y (43/100) m P.n < (y+43/100)^2*exp (-y) := by
    have he : P.raw y (43/100) m P.n =
        (1-y/(31/50))*P.raw 0 (43/100) m P.n + y/(31/50)*P.raw (31/50) (43/100) m P.n := by
      unfold Mix.raw;ring
    rw [he]
    apply lt_of_lt_of_le _ (peak_lower hy hy')
    have hh := low_corner hs hm (Or.inl (rfl : (0:ℝ)=0))
    have hh' := low_corner hs hm (Or.inr (rfl : (31/50:ℝ)=31/50))
    rcases hy.eq_or_lt with h|h
    · rw [← h]; simpa using hh
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hh.le (by linarith))
      (mul_lt_mul_of_pos_left hh' (by positivity))
  obtain ⟨hh,_,hc,_⟩ := blend_bound hs
  have hl := coeff_nonneg hs a ha
  have h₂ : P.raw y (43/100) a n ≤ P.raw y (43/100) a P.n := by
    unfold Mix.raw
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh.le) hc.le) hl))
  refine lt_of_le_of_lt (h₂.trans (P.chord (certify_chord hs) ha ha' (by norm_num)
    (by norm_num) y P.n)) ?_
  have h₃ := h₁ _ (.inl rfl)
  have h₄ := h₁ _ (.inr rfl)
  rcases ha.eq_or_lt with he|he
  · rw [← he]; simpa using h₃
  linarith only [mul_le_mul_of_nonneg_left h₃.le (by linarith : 0 ≤ 1-10*a),
    mul_lt_mul_of_pos_left h₄ (by positivity : 0 < 10*a)]

end
end FixT.Trunc.Many
