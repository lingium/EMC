module

public import FixT.RateCertificates
public import FixT.Mixed

/-! Eliminate the two middle-section probabilities from the positive rate. -/

@[expose] public section
namespace FixT
noncomputable section

structure RateCriteria (A D E p ξ ζ : ℝ) : Prop where
  first : A/10 + D ≤ ζ
  second : (A-ξ)/10 + p*ξ + E ≤ ζ
  mixed : ζ*E ≤ (ζ-A/10)*(ζ-p*ξ)

theorem rate_lower {A D E p ξ ζ w Γ a a' b d : ℝ}
    (hc : RateCriteria A D E p ξ ζ)
    (hξ : 0 ≤ ξ) (hA : ξ ≤ A) (hD : 0 ≤ D) (hE : 0 ≤ E) (hζ : 0 < ζ)
    (ha : a' ≤ a) (ha' : a' ≤ 1/10)
    (hb : 0 ≤ b) (hbd : b ≤ d) (hw : w ≤ 1-d) (hw' : 0 < w)
    (hΓ : 0 ≤ Γ) (hr : (ξ-A*d)*(a-p*b)-D*(d-b)-E*b ≤ w*Γ) :
    max 0 (ξ*a' - ζ*d) ≤ Γ := by
  refine max_le hΓ ?_
  by_cases h : ξ*a' ≤ ζ*d
  · exact (sub_nonpos.mpr h).trans hΓ
  have hd : 0 ≤ d := hb.trans hbd
  have hA' := hξ.trans hA
  have hζ' : p*ξ ≤ ζ := by linarith [hc.second]
  have hpos : 0 ≤ ξ-A*d := by
    apply (mul_le_mul_iff_right₀ hζ).mp
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hA',
      mul_le_mul_of_nonneg_left ha' (mul_nonneg hA' hξ), mul_le_mul_of_nonneg_left hc.first hξ,
      mul_nonneg hD hξ]
  have h₀ : 0 ≤ ζ-D-(A-ξ)*a'-ζ*d := by
    linarith only [hc.first, h, mul_le_mul_of_nonneg_left ha' hA']
  have h₁ : 0 ≤ ζ-E-p*ξ-(A-ξ)*a'+(p*A-ζ)*d := by
    rcases le_total ζ (p*A) with hle | hle
    · linarith only [hc.second,mul_nonneg (sub_nonneg.mpr hle) hd,
        mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hA)]
    · apply (mul_le_mul_iff_right₀ hζ).mp
      linarith only [hc.mixed,
        mul_le_mul_of_nonneg_left (le_of_not_ge h) (sub_nonneg.mpr hle),
        mul_le_mul_of_nonneg_left ha' (mul_nonneg hA' (sub_nonneg.mpr hζ'))]
  apply (mul_le_mul_iff_right₀ hw').mp
  linarith only [hr,mul_nonneg (sub_nonneg.mpr hbd) h₀,mul_nonneg hb h₁,
    mul_le_mul_of_nonneg_left ha hpos,
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (le_of_not_ge h))]

theorem light_rate_criteria {s : ℕ} (hs : 3 ≤ s) :
    let g := p s
    let B := 1+(1-g)*odds s/5
    let Δ := 3*g*(1+g)/32
    RateCriteria ((1+g*(1-g)/2)*B) (Δ*(1+odds s)) (Δ*B^2)
      (p (s+1)) (1-2*g/3) (14/100+g/2) := by
  let g := p s
  let B := 1+(1-g)*odds s/5
  let C := 172/100-135/100*g
  let R := 1+(1-g)*C/5
  let Δ := 3*g*(1+g)/32
  let ξ := 1-2*g/3
  let ζ := 14/100+g/2
  let A := 1+g*(1-g)/2
  have hg : 0 < g := (probs hs).1
  have hg' : g ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hu : 0 ≤ 1-g := by linarith
  have hC : odds s ≤ C := by
    rcases hs.eq_or_lt with h | h
    · subst s; norm_num [C,g,p,odds,x,q]
    exact (LogComparison.simple_ranges h).2.2.1.le
  have hB : B ≤ R := by
    unfold B R
    gcongr
  have hB' : 0 ≤ B := by have := odds_pos hs; unfold B; positivity
  have hz : 0 < ζ := by unfold ζ; positivity
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 ≤ Δ := by unfold Δ; positivity
  have hQ : 0 < 1+g := by positivity
  have he : (1+g)*p (s+1) = g := by unfold g; linarith [(conditional_bias hs).2.2.1]
  have hh := Enclosure.positive_rate g hg.le hg'
  change 7/10000 < ζ-A*R/10-Δ*(1+C) ∧ 7/10000 < (1+g)*(ζ-(A*R-ξ)/10-Δ*R^2)-g*ξ ∧
    7/10000 < (ζ-A*R/10)*((1+g)*ζ-g*ξ)-(1+g)*Δ*ζ*R^2 at hh
  change RateCriteria (A*B) (Δ*(1+odds s)) (Δ*B^2) (p (s+1)) ξ ζ
  have hE : Δ*B^2 ≤ Δ*R^2 := by gcongr
  have hAR := mul_le_mul_of_nonneg_left hB hA.le
  have hξ : 0 ≤ ζ-p (s+1)*ξ := by
    apply (mul_le_mul_iff_right₀ hQ).mp
    rw [mul_sub,← mul_assoc,he]
    unfold ζ ξ
    nlinarith [sq_nonneg g]
  constructor
  · linarith only [hh.1,hAR,mul_le_mul_of_nonneg_left hC hD]
  · apply (mul_le_mul_iff_right₀ hQ).mp
    linarith only [hh.2.1,congrArg (· * ξ) he,
      mul_le_mul_of_nonneg_left hAR hQ.le,mul_le_mul_of_nonneg_left hE hQ.le]
  · refine (mul_le_mul_of_nonneg_left hE hz.le).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl (div_le_div_of_nonneg_right hAR
        (by norm_num : (0:ℝ) ≤ 10))) hξ))
    apply (mul_le_mul_iff_right₀ hQ).mp
    linarith only [hh.2.2,congrArg (fun y => (ζ-A*R/10)*ξ*y) he]

end
end FixT
