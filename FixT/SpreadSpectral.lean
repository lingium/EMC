module

public import FixT.ShiftVariance
public import FixT.ConditionalLinear

/-! Spectral bounds for the response of a difference of two nonnegative functions. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Spread
noncomputable section

variable {z g : ℝ} {V W : Edge} {f h : Edge → ℝ}

theorem first_pair (hz : 0 < z) (hz' : z < 1) (V : Edge) (f h : Edge → ℝ) :
    pair z V (first z V h) f = ∑ S ∈ V.powerset,
      if #S = 1 then coeff z V f S * coeff z V h S else 0 := by
  rw [parseval hz hz']
  refine sum_congr rfl fun S hs => ?_
  rw [first,coeff_spectral hz hz' (mem_powerset.mp hs)]
  split <;> ring

theorem cross_first (hz : 0 < z) (hz' : z < 1) (he : g*(1-z)=z)
    (V : Edge) (f h : Edge → ℝ) :
    pair z V (first z V h) f =
      g * ∑ i ∈ V, Cube.slope z V h i * Cube.slope z V f i := by
  rw [first_eq_lin hz hz' he]
  exact lin_pair hz hz' he .. 

theorem mixed_orth {f h : Edge → ℝ} (hz : 0 < z) (hz' : z < 1) (hg : 0 < g)
    (hu : g ≤ 1) (he : g*(1-z)=z) (V : Edge) :
    pair z V f (Cube.response g V (fun A => f A-h A)) ≤
      bern z V f * (-(bern z V (fun A => f A-h A))/g) +
      pair z V (first z V (fun A => f A-h A)) f +
      g^2*pair z V (fun A => f A-h A/2) (fun A => f A-h A/2) + g/4*pair z V h h := by
  let u := fun A => f A-h A
  let v := fun A => f A-h A/2
  have hmean : bern z V f * (-(bern z V u)/g) =
      ∑ S ∈ V.powerset, if S = ∅ then bern z V f * (-(bern z V u)/g) else 0 := by simp
  have hcoeff (S : Edge) : coeff z V v S = coeff z V f S - coeff z V h S/2 := by
    unfold v
    simp only [div_eq_inv_mul,coeff_sub,coeff_mul]
  rw [hmean,first_pair hz hz',parseval hz hz',parseval hz hz',parseval hz hz',mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun S hs => ?_
  have hsup := mem_powerset.mp hs
  rw [coeff_response hz hz' he hsup]
  have h₁ : 0 ≤ g^2 * (coeff z V v S * coeff z V v S) :=
    mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have h₂ : 0 ≤ g/4 * (coeff z V h S * coeff z V h S) :=
    mul_nonneg (by positivity) (mul_self_nonneg _)
  by_cases h0 : S = ∅
  · subst S
    simp only [v,coeff_empty,factor,card_empty,pow_zero,ite_true,zero_ne_one,ite_false,
      div_neg,one_div] at *
    simp only [div_eq_mul_inv] at *
    linarith only [h₁,h₂]
  rw [ite_eq_right h0]
  by_cases hS : #S = 1
  · rw [ite_eq_left hS,factor,hS,pow_one,div_self (neg_ne_zero.mpr hg.ne'),one_mul,zero_add]
    exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  obtain ⟨hl,hr⟩ := Cube.factor_bounds hg hu (by omega : 2 ≤ #S)
  rw [ite_eq_right hS,hcoeff,coeff_sub]
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (coeff z V f S-coeff z V h S/2)),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (coeff z V h S))]

theorem response_variance (hz : 0 < z) (hz' : z < 1) (hg : 0 < g)
    (hu : g ≤ 1) (he : g*(1-z)=z) (V : Edge) (f : Edge → ℝ) :
    Cube.variance z V (Cube.response g V f) ≤ energy z V f + g^2*pair z V f f := by
  rw [variance_expansion hz hz',energy_eq hz hz',parseval hz hz',mul_sum,← sum_add_distrib]
  refine le_trans (sum_le_sum (s := V.powerset.erase ∅) (g := fun S =>
    (if #S = 1 then coeff z V f S ^ 2 else 0) + g^2*(coeff z V f S * coeff z V f S)) ?_)
      (sum_le_sum_of_subset_of_nonneg (erase_subset ..) ?_)
  · intro S hs
    obtain ⟨hne,hS⟩ := mem_erase.mp hs
    rw [coeff_response hz hz' he (mem_powerset.mp hS),mul_pow,← sq]
    split
    · rename_i h
      rw [factor,h,pow_one,div_self (neg_ne_zero.mpr hg.ne'),one_pow,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
      obtain ⟨hl,hr⟩ := Cube.factor_bounds hg hu (by omega : 2 ≤ #S)
      rw [zero_add]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact sq_le_sq.mpr (by rw [abs_of_pos hg,abs_le]; exact ⟨hl,by nlinarith⟩)
  · intro S _ _
    rw [← sq]
    split <;> positivity

end
end FixT.Spread
