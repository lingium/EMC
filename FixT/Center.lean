module

public import FixT.Gradient

/-! Subtracting the midpoint of the nonconstant spectrum. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT.Cube
noncomputable section
variable {z g : ℝ} {V : Edge} {f h : Edge → ℝ}

def midpoint (g : ℝ) := g*(1-g)/2
def width (g : ℝ) := g*(1+g)/2
def remainder (z g : ℝ) (V : Edge) (f : Edge → ℝ) (A : Edge) :=
  disjointAvg g V f A + midpoint g * f A - (1+midpoint g)*bern z V f

theorem remainder_coeff (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    {S : Edge} (hs : S ⊆ V) (f : Edge → ℝ) :
    coeff z V (remainder z g V f) S =
      if S = ∅ then 0 else ((-g)^#S + midpoint g) * coeff z V f S := by
  unfold remainder
  rw [coeff_sub,coeff_add,coeff_mul,coeff_const hs,coeff_disjoint hz hz' he hs]
  split
  · subst S; rw [coeff_empty,card_empty,pow_zero]; ring
  · ring

theorem remainder_mean (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (V : Edge) (f : Edge → ℝ) : bern z V (remainder z g V f) = 0 := by
  rw [← coeff_empty,remainder_coeff hz hz' he (empty_subset V),ite_eq_left rfl]

theorem remainder_sq (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (V : Edge) (f : Edge → ℝ) :
    pair z V (remainder z g V f) (remainder z g V f) ≤ (width g)^2 * variance z V f := by
  have h₀ := remainder_mean hz hz' he V f
  have hr := variance_expansion hz hz' V (remainder z g V f)
  rw [variance,h₀,zero_pow (by decide : 2 ≠ 0),sub_zero] at hr
  rw [hr,variance_expansion hz hz',mul_sum]
  apply sum_le_sum
  intro S hs
  obtain ⟨hne,hs'⟩ := mem_erase.mp hs
  rw [remainder_coeff hz hz' he (mem_powerset.mp hs'),ite_eq_right hne,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := eigen_range hg hg' #S (card_pos.mpr (nonempty_iff_ne_empty.mpr hne))
  rw [sq_le_sq,abs_of_nonneg (by unfold width; positivity : 0 ≤ width g),abs_le]
  unfold width midpoint
  constructor <;> linarith [h.1,h.2]

theorem pair_cauchy (hz : 0 < z) (hz' : z < 1) (V : Edge) (f h : Edge → ℝ) :
    (pair z V f h)^2 ≤ pair z V f f * pair z V h h := by
  simp only [parseval hz hz',← sq]
  exact sum_mul_sq_le_sq_mul_sq ..

theorem pair_abs (hz : 0 < z) (hz' : z < 1) (V : Edge) (f h : Edge → ℝ) :
    |pair z V f h| ≤ Real.sqrt (pair z V f f * pair z V h h) :=
  (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (pair_cauchy hz hz' V f h))

theorem centered_cmp (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (V : Edge) (f h : Edge → ℝ) :
    |pair z V f (disjointAvg g V h) + midpoint g * pair z V f h -
      (1+midpoint g)*bern z V f*bern z V h| ≤
      Real.sqrt (pair z V f f * ((width g)^2 * variance z V h)) := by
  have heq : pair z V f (disjointAvg g V h) + midpoint g * pair z V f h -
      (1+midpoint g)*bern z V f*bern z V h = pair z V f (remainder z g V h) := by
    rw [mul_right_comm (1+midpoint g)]
    unfold pair remainder
    rw [← bern_mul,← bern_mul,← bern_add,← bern_sub]
    exact bern_congr fun _ _ => by ring
  have hpos : 0 ≤ pair z V f f := (energy_bounds hz hz' V f).1.trans (energy_bounds hz hz' V f).2
  rw [heq]
  exact (pair_abs hz hz' V _ _).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (remainder_sq hz hz' he hg hg' V h) hpos))

theorem bern_abs_sq (hz : 0 < z) (hz' : z < 1) (V : Edge) (f : Edge → ℝ) :
    (bern z V (fun A => |f A|))^2 ≤ pair z V f f := by
  have h := pair_cauchy hz hz' V (fun _ => 1) (fun A => |f A|)
  simpa only [pair,one_mul,bern_one,← sq,sq_abs,one_pow] using h

end
end FixT.Cube
