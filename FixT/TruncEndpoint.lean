module

public import FixT.TruncEndpointRows

/-! Endpoint comparisons for the two product lower bounds. -/

@[expose] public section

open Real Set
namespace FixT.Trunc.Many
noncomputable section

variable {g y h z : ℝ}

theorem t_bounds (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y) :
    0 ≤ T₀ g y := by
  have hh : 0 ≤ 7/10-96/10*g^2 := by nlinarith
  exact mul_nonneg hh (sub_nonneg.mpr hy)

theorem rad_lower (_hg : 0 < g) (hy' : y ≤ 1025/1000) :
    155/1000 + 18/10*g ≤ rad g y := by unfold rad; linarith

theorem R_lower (hy : 62/100 ≤ y) (g : ℝ) :
    10304/10000+18/10*g ≤ R₀ g y := by unfold R₀ rad;linarith

theorem p_bounds (_hg : 0 < g) (hy : 62/100 ≤ y) : 0 ≤ R₀ g y ^ 2 ∧ R₀ g y ^ 2 ≤ P₀ g y :=
  ⟨sq_nonneg _,le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))⟩

theorem rate_bounds (hg : 0 < g) (hu : g ≤ 1/7) (j : Bool) (hl : lo ≤ h) (hh : h ≤ hi) :
    0 < expRate j g h ∧ expRate j g h ≤ rateMax j g h ∧
      rateMax j g h ≤ 3 ∧ 2-g ≤ expRate j g h := by
  obtain ⟨h₁,h₂⟩ := gamma_bounds hg hu
  have hp : 0 < h := by unfold lo at hl;linarith
  have ht := gamma_upper hg (gamma_range hg hu).2
  have ht' := (gamma_range hg hu).1
  cases j
  · simp only [expRate,rateMax,Bool.false_eq_true,ite_false]
    unfold gammaMin gammaMax at *
    refine ⟨by positivity,by linarith,by nlinarith,by nlinarith⟩
  simp only [expRate,rateMax,ite_true]
  have hn : 0 ≤ (1-gamma g)/h := div_nonneg (sub_nonneg.mpr ht.le) hp.le
  refine ⟨by linarith,add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub le_rfl h₁) hp.le),?_,by linarith⟩
  have he : (1-gammaMin g)/h ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    unfold gammaMin
    unfold lo at hl
    nlinarith
  unfold hi at hh
  linarith

theorem slope_initial (hg : 0 < g) (hu : g ≤ 1/7)
    (hy : 62/100 ≤ y) (hy' : y ≤ 1025/1000) (j : Bool) :
    T₀ g y < p₁ j g y hi - expRate j g hi * P₀ g y := by
  have hm : 0 < firstMargin j g y := by
    cases j
    · exact check_0_hi_zero g y hg.le hu hy hy'
    exact check_1_hi_zero g y hg.le hu hy hy'
  have hP := (p_bounds hg hy).1.trans (p_bounds hg hy).2
  have hr := (rate_bounds hg hu j (by norm_num [lo,hi] : lo ≤ hi) le_rfl).2.1
  unfold firstMargin at hm
  linarith only [hm,mul_le_mul_of_nonneg_right hr hP]

theorem endpoint (hg : 0 < g) (hu : g ≤ 1/7)
    (hy : 62/100 ≤ y) (hl : lo ≤ h) (hh : h ≤ hi)
    (hz : 0 ≤ z) (hz' : z ≤ top)
    {j : Bool} (hc : 0 < endpointMargin j h z g y) :
    (P₀ g y+T₀ g y*mid)*exp (expRate j g h*z) ≤ F j g y h z := by
  obtain ⟨hp,hq,hr,_⟩ := rate_bounds hg hu j hl hh
  have hP := (p_bounds hg hy).1.trans (p_bounds hg hy).2
  have hT := t_bounds hg hu hy
  have hQ : 0 ≤ P₀ g y+T₀ g y*mid := by unfold mid; positivity
  have he : rateMax j g h*z ≤ (↑(2 : ℕ):ℝ) := by
    have := mul_le_mul_of_nonneg_right hr hz
    unfold top at hz'
    norm_num
    linarith
  have ht := exp_upper (by decide : 0 < 2) he
  have hen := exp_lower (by decide : 0 < 2) (neg_le_neg he)
  let v := -(rateMax j g h)*z/2
  have heq : expLo 2 (-(rateMax j g h*z)) = num v^2/den v^2 := by
    unfold expLo v
    rw [div_pow,Nat.cast_ofNat,neg_mul]
  rw [heq] at ht hen
  have hx := (mul_le_mul_of_nonneg_left
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq hz)).trans ht) hQ)
  apply hx.trans
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hen.1,← mul_div_assoc,
    le_div_iff₀ (sq_pos_of_pos (den_pos v))]
  exact (sub_pos.mp hc).le

theorem endpoint_hi (hg : 0 < g) (hu : g ≤ 1/7)
    (hy : 62/100 ≤ y) (hy' : y ≤ 1025/1000) (j : Bool) (hz : z = mid ∨ z = top) :
    (P₀ g y+T₀ g y*mid)*exp (expRate j g hi*z) ≤ F j g y hi z := by
  apply endpoint hg hu hy (by norm_num [hi,lo]) le_rfl
  · rcases hz with rfl|rfl <;> norm_num [mid,top]
  · rcases hz with rfl|rfl <;> norm_num [mid,top]
  cases j <;> rcases hz with rfl|rfl
  · exact check_0_hi_mid g y hg.le hu hy hy'
  · exact check_0_hi_top g y hg.le hu hy hy'
  · exact check_1_hi_mid g y hg.le hu hy hy'
  exact check_1_hi_top g y hg.le hu hy hy'

theorem cubic_coefficients (g y h z : ℝ) (j : Bool) :
    F j g y h z = P₀ g y + p₁ j g y h*z+p₂ j g y h*z^2+p₃ j h*z^3 := by
  cases j <;> simp only [F,floorNum,P₀,p₁,p₂,p₃,Bool.false_eq_true,ite_true,ite_false,added] <;> ring

theorem curvature (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y) (j : Bool) :
    0 ≤ p₃ j hi ∧ 3*p₃ j hi ≤ expRate j g hi * p₂ j g y hi := by
  have h₁ : 374/100 ≤ 1+y+4*R₀ g y-2*(1+g) := by linarith [R_lower hy g]
  have h₂ : 374/100 ≤ p₂ j g y hi := by
    have hr : 0 < R₀ g y := by linarith [R_lower hy g]
    apply h₁.trans
    unfold p₂ hi
    exact le_add_of_nonneg_right (by split <;> positivity)
  have h₃ := (rate_bounds hg hu j (by norm_num [lo,hi] : lo ≤ hi) le_rfl).2.2.2
  cases j
  · have hh : 2-1/7 ≤ expRate false g hi := by linarith
    refine ⟨by norm_num [p₃],?_⟩
    exact le_trans (by norm_num [p₃]) (mul_le_mul hh h₂ (by norm_num) (by linarith))
  have h₄ : 2+hi ≤ expRate true g hi := by
    simp only [expRate,ite_true]
    exact le_add_of_nonneg_right (div_nonneg
      (sub_nonneg.mpr (gamma_upper hg (gamma_range hg hu).2).le) (by norm_num [hi]))
  refine ⟨by norm_num [p₃,hi],?_⟩
  exact le_trans (by norm_num [p₃,hi]) (mul_le_mul h₄ h₂ (by norm_num) (by unfold hi at *;linarith))

end
end FixT.Trunc.Many
