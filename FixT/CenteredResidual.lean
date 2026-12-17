module

public import FixT.CapSquare

/-! The centered residual has mean zero on every single-coordinate section. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT.Cube
noncomputable section

def residual (z g : ℝ) (V : Edge) (J : Edge → ℝ) (A : Edge) :=
  response g V J A - first z V J A + bern z V J / g

variable {z g : ℝ} {V : Edge} {i : ℕ}

theorem residual_coeff (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z) (hg : 0 < g)
    (J : Edge → ℝ) {S : Edge} (hs : S ⊆ V) :
    coeff z V (residual z g V J) S =
      if 2 ≤ #S then factor g #S * coeff z V J S else 0 := by
  unfold residual first
  rw [coeff_add,coeff_sub,coeff_response hz hz' he hs,coeff_spectral hz hz' hs,coeff_const hs]
  by_cases h : S = ∅
  · subst S
    norm_num [factor]
    ring
  have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  by_cases h₁ : #S = 1
  · rw [h₁,factor,pow_one,div_self (neg_ne_zero.mpr hg.ne')]
    simp [h]
  simp [h,h₁,show 2 ≤ #S by omega]

theorem residual_square (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 < g) (hg' : g ≤ 1) (V : Edge) (J : Edge → ℝ) :
    pair z V (residual z g V J) (residual z g V J) ≤
      g^2*(pair z V J J - energy z V J) := by
  rw [parseval hz hz',parseval hz hz',energy_eq hz hz',← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun S hs => ?_
  rw [residual_coeff hz hz' he hg J (mem_powerset.mp hs)]
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := factor_bounds hg hg' h
    rw [ite_eq_right (show ¬ #S = 1 by omega),sub_zero,← sq,mul_pow,← sq]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
      (by rw [abs_of_pos hg]; exact abs_le.mpr ⟨hl,hu.trans (pow_le_of_le_one hg.le hg' (by decide))⟩))
      (sq_nonneg _)
  split <;> rw [← sq (coeff _ _ J S)] <;> simp
  positivity

theorem residual_section (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 < g) (hg' : g ≤ 1) (hi : i ∈ V) (J : Edge → ℝ) :
    let R := residual z g V J
    bern z (V.erase i) R = 0 ∧
      (1-z)*pair z (V.erase i) R R ≤ g^2*(pair z V J J - energy z V J) := by
  let R := residual z g V J
  have h₀ : bern z V R = 0 := by
    rw [← coeff_empty]
    simpa using residual_coeff hz hz' he hg J (empty_subset V)
  have h₁ : bern z (V.erase i) (diff i R) = 0 := by
    apply (mul_eq_zero.mp (show sd z * bern z (V.erase i) (diff i R) = 0 by
      rw [← singleton hz hz' hi]; simpa using
        residual_coeff hz hz' he hg J (singleton_subset_iff.mpr hi))).resolve_left
    exact (sd_pos hz hz').ne'
  constructor
  · conv at h₀ => arg 1; arg 2; rw [← insert_erase hi]
    rw [bern_insert (notMem_erase i V),bern_add,bern_mul,bern_mul] at h₀
    unfold diff at h₁
    rw [bern_sub] at h₁
    change bern z (V.erase i) R = 0
    linarith only [h₀,congrArg (z * ·) h₁]
  apply le_trans _ (residual_square hz hz' he hg hg' V J)
  change (1-z)*pair z (V.erase i) R R ≤ pair z V R R
  unfold pair
  conv_rhs => arg 2; rw [← insert_erase hi]
  rw [bern_insert (notMem_erase i V),bern_add,bern_mul,bern_mul]
  exact le_add_of_nonneg_right (mul_nonneg hz.le ((bern_const z _ 0).ge.trans
    (bern_le hz.le hz'.le fun _ _ => mul_self_nonneg _)))

end
end FixT.Cube
