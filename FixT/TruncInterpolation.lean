module

public import FixT.TruncEndpoint

/-! Interpolation along the amplification parameter and the actual bump. -/

@[expose] public section
open Real Set
namespace FixT.Trunc.Many
noncomputable section

variable {g y h z : ℝ}

private theorem cubic_min {a c₀ c₁ c₂ c₃ t l r : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c₃) (hd : 3*c₃ ≤ a*c₂)
    (ht : 0 ≤ t) (hs : t ≤ c₁-a*c₀) (hl : 0 ≤ l) (hz : z ∈ Icc l r) :
    let f := fun u => (c₀+c₁*u+c₂*u^2+c₃*u^3)*exp (-(a*u))-t*u
    min (f l) (f r) ≤ f z := by
  intro f
  let D : Gap := ⟨c₁-a*c₀,2*c₂-a*c₁,3*c₃-a*c₂,-a*c₃,0,a,t,0⟩
  let d := fun u => exp (-(a*u))*D.val u
  have hf (u) (_ : u ∈ Icc l r) : HasDerivAt f (d u) u := by
    have hi := hasDerivAt_id' u
    have hp := (((hi.const_mul c₁).const_add c₀).add ((hi.pow 2).const_mul c₂)).add
      ((hi.pow 3).const_mul c₃)
    have he := (hi.const_mul a).neg.exp
    convert (hp.mul he).sub (hi.const_mul t) using 1
    simp only [d,D,Gap.val]
    norm_num
    rw [exp_neg]
    field_simp
    ring
  have h₁ : 0 ≤ D.val 0 := by simpa [D,Gap.val,sub_nonneg]
  have h₂ (u) (hu : 0 ≤ u) : D.second u ≤ 0 := by
    simp only [D,Gap.second]
    linarith only [hd,show 0 ≤ a*c₃*u by positivity,
      show 0 ≤ exp (0+a*u)*(a^2*t) by positivity]
  by_contra! h
  obtain ⟨u,hu,v,_,huv,hneg,hpos⟩ := valley hf hz (lt_min_iff.mp h).1 (lt_min_iff.mp h).2
  have hv : 0 < D.val v := pos_of_mul_pos_right hpos (exp_pos _).le
  have hu' : D.val u < 0 := neg_of_mul_neg_right hneg (exp_pos _).le
  exact hu'.not_ge ((le_min h₁ hv.le).trans
    (above_endpoints (fun x _ => D.deriv_val x) (fun x _ => D.deriv_first x)
      (fun x hx => h₂ x hx.1) ⟨hl.trans hu.1,huv.le⟩))

theorem hi_uniform (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y)
    (hy' : y ≤ 1025/1000) (hz : 0 ≤ z) (hz' : z ≤ top) (j : Bool) :
    P₀ g y + T₀ g y*min z mid ≤ F j g y hi z*exp (-(expRate j g hi*z)) := by
  let a := expRate j g hi
  have ha : 0 < a := (rate_bounds hg hu j (by norm_num [lo,hi]) le_rfl).1
  obtain ⟨hc,hd⟩ := curvature hg hu hy j
  have ht := t_bounds hg hu hy
  have hs := slope_initial hg hu hy hy' j
  have he (u : ℝ) (hu' : u = mid ∨ u = top) :
      P₀ g y + T₀ g y*mid ≤ F j g y hi u*exp (-(a*u)) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact endpoint_hi hg hu hy hy' j hu'
  rcases le_total z mid with h|h
  · have hh := cubic_min ha.le hc hd ht hs.le le_rfl
      (show z ∈ Icc 0 mid from ⟨hz,h⟩)
    simp only [← cubic_coefficients, mul_zero,neg_zero,exp_zero,mul_one,sub_zero] at hh
    rw [min_eq_left h,← le_sub_iff_add_le]
    refine le_trans (le_min ?_ ?_) hh
    · simp
    · exact le_sub_iff_add_le.mpr (he mid (.inl rfl))
  · have hh := cubic_min ha.le hc hd le_rfl (ht.trans hs.le) (by norm_num [mid] : 0 ≤ mid)
      (show z ∈ Icc mid top from ⟨h,hz'⟩)
    simp only [← cubic_coefficients, zero_mul, sub_zero] at hh
    rw [min_eq_right h]
    exact (le_min (he mid (.inl rfl)) (he top (.inr rfl))).trans hh

private theorem from_reciprocal_ends {a b c d e j k x l u : ℝ} (hd : 0 ≤ d)
    (hl : 0 < l) (hu : l < u) (hx : x ∈ Icc l u)
    (h₀ : d*exp (j+a*l+b/l) ≤ k+c*l + e/l)
    (h₁ : d*exp (j+a*u+b/u) ≤ k+c*u + e/u)
    (h₂ : e ≤ d*exp (j+a*x+b/x)*b) :
    d*exp (j+a*x+b/x) ≤ k+c*x + e/x := by
  let F := j+a*x+b/x
  let m := d*exp F
  have hx' := hl.trans_le hx.1
  have hu' := hl.trans hu
  have hm : 0 ≤ m := mul_nonneg hd (exp_pos _).le
  have tangent (t : ℝ) : m*(1+(j+a*t+b/t)-F) ≤ d*exp (j+a*t+b/t) := by
    rw [show 1+(j+a*t+b/t)-F = j+a*t+b/t-F+1 by ring]
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) hm).trans_eq ?_
    unfold m
    rw [mul_assoc,← exp_add,add_sub_cancel]
  have hleft := (tangent l).trans h₀
  have hright := (tangent u).trans h₁
  have hdiff : 0 ≤ (m*b-e)*((u-x)/l+(x-l)/u-(u-l)/x) := by
    apply mul_nonneg (sub_nonneg.mpr h₂)
    have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1))
      (sub_nonneg.mpr hu.le)
    field_simp
    linarith only [hn]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  change (u-l)*m ≤ _
  have he : m*F = m*(j+a*x+b/x) := rfl
  simp only [div_eq_mul_inv] at hleft hright hdiff he ⊢
  linarith only [mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hx.1),hdiff,
    congrArg (fun t => (u-l)*t) he]

private theorem reciprocal_bound (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y)
    (hl : lo ≤ h) (_hh : h ≤ hi) :
    g*(2*(R₀ g y+top)-2-g) ≤
      (P₀ g y + T₀ g y*mid)*exp (expRate true g h*top) * (1-gamma g) := by
  have he : 1+2*top ≤ exp (expRate true g h*top) := by
    have hh' : 2 ≤ expRate true g h := by
      simp only [expRate,ite_true]
      have hp : 0 ≤ h := (show 0 ≤ lo by norm_num [lo]).trans hl
      have hx := div_nonneg (sub_nonneg.mpr (gamma_upper hg (gamma_range hg hu).2).le) hp
      linarith
    apply le_trans _ (add_one_le_exp _)
    unfold top
    linarith
  have hP : R₀ g y^2 ≤ P₀ g y+T₀ g y*mid :=
    (p_bounds hg hy).2.trans (le_add_of_nonneg_right (mul_nonneg (t_bounds hg hu hy) (by norm_num [mid])))
  have hh₁ : g/(2*(1+g)) ≤ 1-gamma g := by
    rw [div_le_iff₀ (by positivity)]
    have hγ := mul_le_mul_of_nonneg_right (gamma_range hg hu).2 (by positivity : 0 ≤ 1+g)
    rw [div_mul_eq_mul_div,add_mul,div_mul_cancel₀ _ (by positivity : 1+g ≠ 0)] at hγ
    linarith
  have hp := (sq_nonneg _).trans hP
  have hlower := mul_le_mul (mul_le_mul hP he (by norm_num [top]) hp) hh₁ (by positivity)
    (mul_nonneg hp (exp_pos _).le)
  apply le_trans _ hlower
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hb : 2*(1+g) ≤ (2+g-2*top)*(1+2*top) := by unfold top; linarith
  have hd : 0 < 2+g-2*top := by unfold top; linarith
  have hc : 2*(1+g)*(2*(R₀ g y+top)-2-g) ≤ R₀ g y^2*(1+2*top) := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (R₀ g y)),
      mul_nonneg (show 0 ≤ 2*(1+g) by positivity) (sq_nonneg (R₀ g y-(2+g-2*top)))]
  linarith only [mul_le_mul_of_nonneg_left hc hg.le]

theorem top_uniform (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y)
    (hy' : y ≤ 1025/1000) (hl : lo ≤ h) (hh : h ≤ hi) (j : Bool) :
    (P₀ g y + T₀ g y*mid)*exp (expRate j g h*top) ≤ F j g y h top := by
  cases j
  · simpa only [expRate,F,Bool.false_eq_true,ite_false] using
      endpoint_hi hg hu hy hy' false (Or.inr (rfl : top = top))
  let U := R₀ g y + top
  let k := floorNum g U y top + top*(2*U*g)
  let b := (1-gamma g)*top
  let e := g*(2*U-2-g)*top
  have hP := (p_bounds hg hy).1.trans (p_bounds hg hy).2
  have hd := add_nonneg hP (mul_nonneg (t_bounds hg hu hy) (by norm_num [mid] : 0 ≤ mid))
  have heq (x : ℝ) : expRate true g x*top = 2*top+top*x+b/x := by
    unfold expRate b; simp only [ite_true];ring
  have hf (x : ℝ) : F true g y x top = k+top*U^2*x+e/x := by
    unfold F k e U
    simp only [ite_true,added]
    ring
  have h₀ := endpoint hg hu hy le_rfl (by norm_num [hi,lo]) (by norm_num [top]) le_rfl
    (check_1_lo_top g y hg.le hu hy hy')
  have h₁ := endpoint_hi hg hu hy hy' true (Or.inr (rfl : top = top))
  rw [heq,hf] at h₀ h₁ ⊢
  apply from_reciprocal_ends hd (by norm_num [lo]) (by norm_num [lo,hi]) ⟨hl,hh⟩ h₀ h₁
  rw [← heq]
  unfold e b U
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (reciprocal_bound hg hu hy hl hh) (by norm_num [top])

end
end FixT.Trunc.Many
