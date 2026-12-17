module

public import FixT.TruncScaledAngle

/-!
# Scalar contradiction in the large range

The lower product comparison has already been made on each finite cube,
so only the scalar full amplification is needed from that construction.
The angular expression is in its original, unrescaled form.
-/

@[expose] public section
open Real
namespace FixT.Trunc
noncomputable section

def limitUpper (s : ℕ) (P : Angle) (a L y k : ℝ) :=
  let c := 1-x s
  let g := p s
  let q := 1-a
  P.bound g (c*unit s) c (c*(1-g*rho s*q)) (rho s*q/unit s)
    (correction s a) L (P.expense g c (unit s) k a) y

namespace Many
variable {s : ℕ} {a y L n r Z : ℝ}

theorem correction_eq (hs : 7 ≤ s) (a : ℝ) : correction s a = (data s).rem a := by
  have he : (data s).ρ = rho s := (rho_eq hs).symm
  unfold correction Mix.rem Mix.R₂ Mix.V Mix.ui Mix.U Mix.ε
  dsimp only [Weighted.V,Weighted.E,Weighted.eps,smallW,unit]
  rw [← he]
  simp only [Mix.ρ,Mix.u,data]
  rw [inv_pow]
  ring

theorem limit_upper (hs : 7 ≤ s) (h : Initial s a y n L) (r : ℝ) :
    limitUpper s ((data s).rotation r a) a L y (31/50) ≤
      (data s).raw y r a n := by
  let P := data s
  have hp := data_good hs
  have hU : P.U = unit s := by rw [Mix.U,Mix.ε,show P.ρ = rho s from (rho_eq hs).symm]; rfl
  have he : P.bₐ a = (1-x s)*(1-p s*rho s*(1-a)) := by
    rw [Mix.bₐ,Mix.ε,show P.ρ = rho s from (rho_eq hs).symm];rfl
  have hc : chiMax s = p s/4 := many_chi hs
  have hL : P.L a*n = envelope s a n := by
    unfold Mix.L Mix.ci envelope coeff₀ coeff₁
    rw [hc]
    unfold P data
    dsimp only
    ring
  have hρ : P.ρ*(1-a)*P.ui = rho s*(1-a)/unit s := by
    rw [Mix.ui,hU,show P.ρ = rho s from (rho_eq hs).symm,div_eq_mul_inv]
  have heq := Mix.summary (P := P) hp y r a n
  dsimp only at heq
  rw [hL,he,hρ,hU] at heq
  change _ ≤ P.raw y r a n
  rw [← heq, limitUpper, correction_eq hs]
  have hnn := (blend_bound hs).1
  have h₁ : 0 ≤ 2*(P.rotation r a).h*P.c := by
    rw [Mix.eval_h hp]
    exact mul_nonneg (mul_nonneg (by norm_num) hnn.le) (blend_bound hs).2.2.1.le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.mixed h₁)

def capInput (s : ℕ) (a y n : ℝ) : Prop :=
  let W := manyW s
  negMin (p s) ≤ unit s^2*n →
    0 ≤ W.expectation a (unit s^2*y/(1-a)) (unit s^2*n/(1-a))
      (W.p₀+(-4/25)*a) (W.n₀+W.n₁*a)

def baseInput (s : ℕ) (a y L : ℝ) : Prop :=
  (43/100+y)^2*exp (-y) ≤ limitUpper s ((data s).rotation (43/100) a) a L y (31/50)

def peakInput (s : ℕ) (a y L Z : ℝ) : Prop :=
  let g := p s
  let r := rad g y
  (P₀ g y+T₀ g y*min (min Z top) mid)*exp (-(gamma g*y)) ≤
    limitUpper s ((data s).rotation r a) a L y (31/50)

theorem many_false (hs : 7 ≤ s) (h : Initial s a y n L)
    (hc : capInput s a y n)
    (hl : y ≤ 31/50 → baseInput s a y L)
    (hh : 62/100 ≤ y → ∃ Z, Reach (p s) y n Z ∧ peakInput s a y L Z) : False := by
  have hv := h.many_rough hs
  have ht : unit s^2*n < negMin (p s) := large_negative hs h.middle h.small hv.le
    (mul_le_mul_of_nonneg_left h.order (sq_nonneg _)) hc
  have hn := (neg_normalized hs ht).le
  have hy' := h.many_fine hs hn
  have hy₀ := h.neg.trans h.order
  rcases le_total y (31/50) with hy|hy
  · have h₀ := low_compare hs h.middle h.small hy₀ hy hn
    rw [add_comm y] at h₀
    exact h₀.not_ge ((hl hy).trans (limit_upper hs h _))
  have hy₁ : 62/100 ≤ y := by linarith
  obtain ⟨Z,H,H'⟩ := hh hy₁
  obtain ⟨hg,hu⟩ := g_range hs
  have hd : p s ≤ 1/10 ∨ 1/9 ≤ p s := by
    by_cases hs' : 10 ≤ s
    · exact .inl (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs'))
    · exact .inr (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast (show s ≤ 9 by omega)))
  have hp : y ≤ 41/40-3/4*a := by linarith
  have hB := H.blend_le hg hu hd hy₁ (by linarith [h.middle]) h.neg hn
  have hu' := high_compare hs h.middle h.small hy₁ hp h.neg hn
  exact hu'.not_ge ((mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (t_bounds hg hu hy₁)))
    (exp_pos _).le).trans (H'.trans (limit_upper hs h _)))

end Many
end
end FixT.Trunc
