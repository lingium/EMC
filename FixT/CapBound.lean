module

public import FixT.SectionIdentity
public import FixT.SectionFour
public import FixT.SectionMany

/-! Scalar end of the marked-coordinate comparison. -/

@[expose] public section
namespace FixT.Cap
noncomputable section

variable {s : ℕ} {a β η : ℝ}

theorem density_ceiling (hs : 3 ≤ s) : x (s+1) ≤ 633/1000-15/100*p s := by
  rcases hs.eq_or_lt with he | he
  · subst s; norm_num [p,x,q]
  have h := (LogComparison.parameter_ranges he).2.2.1
  have hg : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he)
  have hp := (probs hs).1
  unfold Bernstein.blo at h
  rw [show x (s+1) = 1 - baseMass s by simp only [x,baseMass,Nat.add_sub_cancel]]
  nlinarith [mul_le_mul_of_nonneg_left hg hp.le]

theorem secant_domain (hs : 3 ≤ s) (hb : β ≤ x (s+1)*(1-a)) (hy : η+p s*β ≤ a)
    (hη : η ≤ 1) : β ≤ z (p s)*(1-η) := by
  have hp := (probs hs).1
  have hg : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hx : 0 < x (s+1) := by linarith [(phase_bounds (show 3 ≤ s+1 by omega)).1]
  have hh : (1-p s*z (p s))*x (s+1) ≤ z (p s) := by
    have hpos : 0 ≤ 1-p s*z (p s) := by unfold z; nlinarith
    exact (mul_le_mul_of_nonneg_left (density_ceiling hs) hpos).trans
      (Bernstein.middle_margin _ hp.le hg).le
  apply (mul_le_mul_iff_right₀ (show 0 < 1+p s*x (s+1) by positivity)).mp
  linarith only [hb,mul_le_mul_of_nonneg_left hy hx.le,
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hη)]

theorem four_cap (ha : a ≤ 62/100) (hb : 0 ≤ β) (hy : 0 ≤ η) (hy' : η ≤ 54/100)
    (hk : β ≤ x 4*(1-a)) (hd : η+p 3*β ≤ a)
    (hP : sectionValue (p 3) (baseMass 3) (1-x 3) (odds 3) (rho 3) a β η ≤ 0) :
    η < 32/100 := by
  rw [← section_identity] at hP
  by_contra! h
  exact hP.not_gt (four_checks.cap (by norm_num [p,z]) (by norm_num) ha hb hy hy' hd
    (secant_domain (s := 3) (by decide) hk hd (by linarith)) h)

theorem many_cap (hs : 4 ≤ s) (ha : a ≤ 8/10) (hb : 0 ≤ β) (hy : 0 ≤ η) (hy' : η ≤ 64/100)
    (hk : β ≤ x (s+1)*(1-a)) (hd : η+p s*β ≤ a) (hm : 1/4 ≤ β+odds s*η)
    (hP : sectionValue (p s) (baseMass s) (1-x s) (odds s) (rho s) a β η ≤ 0) :
    η < 3/10 ∧ a < 1/2 := by
  rw [← section_identity] at hP
  have hs' : 3 ≤ s := by omega
  have hp := (probs hs').1
  have hg : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  obtain ⟨h₁,h₂⟩ := many_checks s hs
  have ht : η < 3/10 := by
    by_contra! h
    exact hP.not_gt (h₁.cap (by unfold z; linarith) (by norm_num) ha hb hy hy' hd
      (secant_domain hs' hk hd (by linarith)) h)
  refine ⟨ht,?_⟩
  by_contra! h
  have hβ : β ≤ 1/3 := by
    have hx : 0 < x (s+1) := by linarith [(phase_bounds (show 3 ≤ s+1 by omega)).1]
    nlinarith [density_ceiling hs',mul_le_mul_of_nonneg_right h hx.le]
  have hl : cut (p s)*(1/4-β) ≤ η := by
    have hc : 0 ≤ cut (p s) := by unfold cut; positivity
    have hu : cut (p s)*odds s ≤ 1 :=
      (mul_le_mul_of_nonneg_left (LogComparison.parameter_ranges hs).2.1 hc).trans
        (Bernstein.section_bound _ hp.le hg).le
    linarith only [mul_le_mul_of_nonneg_left hm hc,mul_le_mul_of_nonneg_right hu hy]
  exact hP.not_gt (h₁.half h₂ hp.le hg ha hb hβ hy ht.le hl h)

end
end FixT.Cap
