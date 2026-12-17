module

public import FixT.Mixed

/-! Spectral completion with the degree-two multiplier subtracted. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge
namespace FixT.Cube
noncomputable section

variable {z g h : ℝ} {V S : Edge}

theorem shift_mode (hg : 0 < g) (hg' : g ≤ 1) (hh : 0 < h)
    (d : ℕ) (a b : ℝ) :
    b*((1+g)*(if d = 1 then a else 0) - g*a + (if d = 0 then (g-1/g)*a else 0))
      - g*(1+g)/(4*h)*(b-h*a+(if d = 0 then h else 0))^2 ≤ b*(factor g d*a) := by
  have hp : 0 < g*(1+g)/(4*h) := by positivity
  by_cases hd : d = 0
  · subst d
    norm_num [factor]
    have hx := mul_nonneg hp.le (sq_nonneg (b-h*a+h))
    simp only [div_eq_mul_inv] at hx ⊢
    linarith only [hx]
  by_cases he : d = 1
  · subst d
    rw [factor,pow_one,div_self (neg_ne_zero.mpr hg.ne'),ite_eq_left rfl,ite_eq_right hd,
      ite_eq_right hd]
    linarith only [mul_nonneg hp.le (sq_nonneg (b-h*a))]
  rw [ite_eq_right he,ite_eq_right hd,ite_eq_right hd]
  obtain ⟨hl,hu⟩ := factor_bounds hg hg' (by omega : 2 ≤ d)
  have hl' := mul_nonneg (show 0 ≤ factor g d + g by linarith) (sq_nonneg (b+h*a))
  have hu' := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (b-h*a))
  rw [div_mul_eq_mul_div,sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [hl',hu']

theorem shift_energy (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 < g) (hg' : g ≤ 1) (hh : 0 < h)
    (V : Edge) (J G : Edge → ℝ) :
    let Y := first z V J
    let W := fun A => G A - h*J A + h
    pair z V G (fun A => (1+g)*Y A - g*J A + (g-1/g)*bern z V J) -
      g*(1+g)/(4*h)*pair z V W W ≤ pair z V G (response g V J) := by
  dsimp only
  rw [parseval hz hz',parseval hz hz',parseval hz hz',mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun S hs => ?_
  have hs' := mem_powerset.mp hs
  rw [coeff_add,coeff_sub,coeff_mul,coeff_mul,coeff_const hs',
    coeff_add,coeff_sub,coeff_mul,coeff_const hs',coeff_response hz hz' he hs']
  unfold first
  rw [coeff_spectral hz hz' hs']
  have h₀ : (if S = ∅ then (g-1/g)*bern z V J else 0) =
      (if #S = 0 then (g-1/g)*coeff z V J S else 0) := by
    by_cases h : S = ∅
    · subst S; simp
    simp [h]
  rw [h₀,← sq,ite_mul,one_mul,zero_mul]
  simpa only [card_eq_zero] using shift_mode hg hg' hh #S (coeff z V J S) (coeff z V G S)

theorem first_inner (hz : 0 < z) (hz' : z < 1) (V : Edge) (J : Edge → ℝ) :
    pair z V (first z V J) J = energy z V J := by
  rw [energy_eq hz hz',parseval hz hz']
  refine sum_congr rfl fun S hs => ?_
  unfold first
  rw [coeff_spectral hz hz' (mem_powerset.mp hs)]
  split <;> ring

theorem first_zero (hz : 0 < z) (hz' : z < 1) (V : Edge) (J : Edge → ℝ) :
    bern z V (first z V J) = 0 := by
  rw [← coeff_empty]
  unfold first
  rw [coeff_spectral hz hz' (empty_subset V)]
  simp

end
end FixT.Cube
