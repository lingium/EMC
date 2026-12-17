module

public import FixT.Spectrum

/-! High-degree spectral estimates. Retaining the mixed term makes the
quadratic estimate tight at both degree two and degree three. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT.Cube
noncomputable section

variable {z g : ℝ} {V S : Edge} {f : Edge → ℝ}

def first (z : ℝ) (V : Edge) (f : Edge → ℝ) :=
  spectral z V (fun d => if d = 1 then 1 else 0) f

def energy (z : ℝ) (V : Edge) (f : Edge → ℝ) := pair z V (first z V f) (first z V f)

def response (g : ℝ) (V : Edge) (f : Edge → ℝ) (A : Edge) := -disjointAvg g V f A / g

def factor (g : ℝ) (d : ℕ) := (-g)^d / (-g)

theorem coeff_response (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hs : S ⊆ V) (f : Edge → ℝ) :
    coeff z V (response g V f) S = factor g #S * coeff z V f S := by
  have hh : response g V f = fun A => (-g)⁻¹ * disjointAvg g V f A := by
    funext A
    unfold response
    ring
  rw [hh,coeff_mul,coeff_disjoint hz hz' he hs,factor]
  ring

theorem response_mean (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (V : Edge) (f : Edge → ℝ) :
    bern z V (response g V f) = -bern z V f / g := by
  have h := coeff_response hz hz' he (empty_subset V) f
  rw [coeff_empty,coeff_empty,factor,card_empty,pow_zero] at h
  rw [h]; ring

theorem energy_eq (hz : 0 < z) (hz' : z < 1) (V : Edge) (f : Edge → ℝ) :
    energy z V f = ∑ S ∈ V.powerset, if #S = 1 then (coeff z V f S)^2 else 0 := by
  rw [energy,parseval hz hz']
  refine sum_congr rfl fun S hs => ?_
  rw [first,coeff_spectral hz hz' (mem_powerset.mp hs)]
  split <;> ring

theorem energy_bounds (hz : 0 < z) (hz' : z < 1) (V : Edge) (f : Edge → ℝ) :
    0 ≤ energy z V f ∧ energy z V f ≤ pair z V f f := by
  rw [energy_eq hz hz',parseval hz hz']
  constructor
  · exact sum_nonneg fun _ _ => by split <;> positivity
  · exact sum_le_sum fun _ _ => by rw [← sq]; split <;> first | exact le_rfl | positivity

theorem factor_bounds (hg : 0 < g) (hg' : g ≤ 1) {d : ℕ} (hd : 2 ≤ d) :
    -g ≤ factor g d ∧ factor g d ≤ g^2 := by
  induction d,hd using Nat.le_induction with
  | base =>
    rw [factor,pow_two,mul_div_cancel_right₀ _ (neg_ne_zero.mpr hg.ne')]
    exact ⟨le_rfl,(neg_nonpos.mpr hg.le).trans (sq_nonneg _)⟩
  | succ d _ ih =>
    rw [show factor g (d+1) = factor g d * -g by unfold factor; rw [pow_succ]; ring]
    have hh := ih.2.trans (pow_le_one₀ hg.le hg')
    constructor <;> nlinarith [ih.1]

theorem mixed_mode (hg : 0 < g) (hg' : g ≤ 1) (d : ℕ) (a : ℝ) :
    a * (factor g d * a) ≤ (1-g^2)*(if d = 1 then a^2 else 0) + g^2*(a*a) := by
  by_cases hd : d = 1
  · subst d
    rw [factor,pow_one,div_self (neg_ne_zero.mpr hg.ne'),ite_eq_left rfl]; exact le_of_eq (by ring)
  rw [ite_eq_right hd]
  have hf : factor g d ≤ g^2 := by
    by_cases h : d = 0
    · subst d
      exact (div_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hg.le)).trans (sq_nonneg _)
    exact (factor_bounds hg hg' (by omega : 2 ≤ d)).2
  linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg a)]

theorem square_mode (hg : 0 < g) (hg' : g ≤ 1) (d : ℕ) (a : ℝ) :
    (factor g d * a) * (factor g d * a) + g*(1-g)*(a*(factor g d*a)) ≤
      (1+g*(1-g)-g^3)*(if d = 1 then a^2 else 0) + g^3*(a*a) +
      (g⁻¹^2-(1-g)-g^3)*(if d = 0 then a^2 else 0) := by
  by_cases hd : d = 0
  · subst d
    simp only [factor,pow_zero,one_div,inv_neg,ite_true,zero_ne_one,ite_false]
    apply le_of_eq
    field_simp
    ring
  by_cases h : d = 1
  · subst d
    rw [factor,pow_one,div_self (neg_ne_zero.mpr hg.ne'),ite_eq_left rfl,ite_eq_right hd]
    exact le_of_eq (by ring)
  rw [ite_eq_right hd,ite_eq_right h]
  obtain ⟨h₁,h₂⟩ := factor_bounds hg hg' (by omega : 2 ≤ d)
  have hp := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  linarith only [mul_nonneg hp (sq_nonneg a)]

theorem mixed_estimate (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 < g) (hg' : g ≤ 1) (V : Edge) (f : Edge → ℝ) :
    pair z V f (response g V f) ≤ (1-g^2)*energy z V f + g^2*pair z V f f := by
  rw [energy_eq hz hz',parseval hz hz',parseval hz hz',mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S hs => ?_
  rw [coeff_response hz hz' he (mem_powerset.mp hs)]
  exact mixed_mode hg hg' ..

theorem square_estimate (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 < g) (hg' : g ≤ 1) (V : Edge) (f : Edge → ℝ) :
    pair z V (response g V f) (response g V f) + g*(1-g)*pair z V f (response g V f) ≤
      (1+g*(1-g)-g^3)*energy z V f + g^3*pair z V f f +
      (g⁻¹^2-(1-g)-g^3)*(bern z V f)^2 := by
  have heq : (bern z V f)^2 =
      ∑ S ∈ V.powerset, if #S = 0 then (coeff z V f S)^2 else 0 := by
    simp [card_eq_zero]
  rw [energy_eq hz hz',heq,parseval hz hz',parseval hz hz',parseval hz hz']
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S hs => ?_
  rw [coeff_response hz hz' he (mem_powerset.mp hs)]
  exact square_mode hg hg' ..

end
end FixT.Cube
