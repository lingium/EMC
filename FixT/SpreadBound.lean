module

public import FixT.SpreadScalar

/-! Scalar deductions from the two finite tests. -/

@[expose] public section
open FixT.Trunc
namespace FixT.Spread
noncomputable section
variable {s : ℕ} {a θ v m E : ℝ}

theorem pivot_criterion (hs : 10 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (ht : 27/100 ≤ θ) (ht' : θ ≤ 64/100) (hv : p s*θ^2 ≤ v)
    (hp : θ ≤ E)
    (hb : (6/5*q (s+1)*(level s-scoreMax s a a θ)-9/25*(1-2*θ))*E-9/25*θ^2 ≤
      factor s^2*(v-p s*θ^2) + p s^2*q (s+1)*(a+factor s^2*odds (s+1)*a)) :
    8/100 ≤ max (1/4) θ*a + 735/1000*v := by
  obtain ⟨hg,hu⟩ := small_bias hs
  have hq := (probs (by omega : 3 ≤ s+1)).2.1
  have hq' := bias_inverse (by omega : 3 ≤ s)
  have hq₀ : 1-p s ≤ q (s+1) := by
    have hh := (probs (by omega : 3 ≤ s+1)).2.2
    linarith only [hq',mul_nonneg hg.le (show 0 ≤ 1-q (s+1) by linarith
      [(probs (by omega : 3 ≤ s+1)).1])]
  have he : (factor s*a-a)/p s = cost s*a := by
    unfold factor;field_simp;ring
  have hlevel : (1-p s)*(1-θ)+p s/2-7/4*a ≤ q (s+1)*(level s-scoreMax s a a θ) := by
    rw [scoreMax,he,factor]
    linarith only [mul_le_mul_of_nonneg_left (level_lower hs) hq.le,
      mul_le_mul_of_nonneg_right hq₀ (show 0 ≤ 1-θ by linarith),
      mul_le_mul_of_nonneg_right (cost_bounds hs).2 ha,congrArg (fun x => x*cost s*a) hq',
      congrArg (fun x => x*p s) hq']
  have hpos : 0 ≤ 6/5*((1-p s)*(1-θ)+p s/2-7/4*a)-9/25*(1-2*θ) := by
    linarith only [hg,hu,ht,ht',ha',mul_nonneg hg.le (show 0 ≤ θ by linarith)]
  have hL : (6/5*((1-p s)*(1-θ)+p s/2-7/4*a)-9/25*(1-2*θ))*θ ≤
      (6/5*q (s+1)*(level s-scoreMax s a a θ)-9/25*(1-2*θ))*E :=
    mul_le_mul (by linarith only [hlevel]) hp (by linarith) (by linarith only [hlevel,hpos])
  have hF := factor_bounds hs
  have h₁ := mul_le_mul_of_nonneg_right hF.2.2.1 (sub_nonneg.mpr hv)
  have h₂ : p s*q (s+1) ≤ 1/11 := by linarith only [hq',mul_le_mul_of_nonneg_right hu hq.le]
  have h₃ : factor s^2 * odds (s+1) ≤ (14/10)*(7/4) :=
    mul_le_mul (by linarith only [hF.2.2.1,hu]) (odds_cap hs).2 (odds_cap hs).1.le (by norm_num)
  have h₄ : p s*q (s+1)*(1+factor s^2*odds (s+1)) ≤ 1/3 := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (mul_nonneg hg.le hq.le)]
  apply final_comparison hg.le hu ha ha' ht ht'
  linarith only [hb,hL,h₁,mul_le_mul_of_nonneg_right h₄ (mul_nonneg hg.le ha),
    mul_nonneg (sq_nonneg (p s)) (sq_nonneg θ)]

theorem scalar_bound (hs : 10 ≤ s) (ha : 0 < a)
    (hv : 0 ≤ v) (hv' : v ≤ a + odds (s+1)*a)
    (h₁ : level s*a ≤ control s a a + v)
    (h₂ : level s*a ≤ control s a a + m + (factor s-1)/4*v)
    (hf : ∀ u : ℝ, 4*u^3*m - 3*u^4*a + 9/16*(4*(-2*u/3)^3*(m-v)-3*(-2*u/3)^4*a) ≤
      v*(3*v+(1-39/10*p s)*max θ (26/100)^2))
    (hp : 27/100 < θ → a ≤ 1/10 → 8/100 ≤ max (1/4) θ*a + 735/1000*v) :
    8/100 ≤ max (1/4) θ*a+735/1000*v := by
  by_contra! h
  obtain ⟨hg,hu⟩ := small_bias hs
  have hb := score_bound hs ha.le
  have hl : a*(978/1000-7/4*a) ≤ v := by
    linarith only [hb,h₁,mul_le_mul_of_nonneg_left hu ha.le]
  have ha' := mass_small ha.le hv hl h
  let R := v/a
  let t := m/a
  have hr : 4/5 ≤ R := (le_div_iff₀ ha).mpr (by
    linarith only [hl,mul_le_mul_of_nonneg_left ha'.le ha.le,ha])
  have hr' : R ≤ 11/4 := (div_le_iff₀ ha).mpr (by
    linarith only [hv',mul_le_mul_of_nonneg_right (odds_cap hs).2 ha.le])
  have he : a*R = v := mul_div_cancel₀ _ ha.ne'
  have hm : a*t = m := mul_div_cancel₀ _ ha.ne'
  have ht₀ : 1-22/100*p s-7/4*a-7/16*p s*R ≤ t := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hb,h₂,hm,congrArg (fun x => p s*x) he,
      mul_le_mul_of_nonneg_right (factor_bounds hs).2.2.2 hv]
  have h₄ : 2/3*t^3 ≤ 3*(a*R)+(1-39/10*p s)*max θ (26/100)^2 := by
    rw [he]
    have hpos : 0 < v := he ▸ mul_pos ha (by linarith)
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hf t,congrArg (fun x => t^3*x) hm]
  have hθ := pivot_large hg.le hu ha.le hr hr' ht₀ h₄ (by rw [he];exact h)
  exact (hp hθ ha'.le).not_gt h

end
end FixT.Spread
