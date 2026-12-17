module

public import FixT.Sections

/-! A lower bound on the contribution of rows staying in the middle. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {V A : Edge} {T : Table} {s i : ℕ}

theorem pair_nonneg {z : ℝ} {f h : Edge → ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hf : ∀ A ⊆ V, 0 ≤ f A) (hh : ∀ A ⊆ V, 0 ≤ h A) : 0 ≤ pair z V f h :=
  (bern_const ..).ge.trans (bern_le hz hz' fun A ha => mul_nonneg (hf A ha) (hh A ha))

theorem chi_quarter (hs : 8 ≤ s) : chiMax s = p s/4 := by
  have hs' : 3 ≤ s := by omega
  have hp := (probs hs').1
  have hc : odds s ≤ 2 := by
    have := (LogComparison.simple_ranges (by omega : 4 ≤ s)).2.2.1
    linarith
  have hz : p (s+1) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 8 ≤ s+1 by omega))
  rw [chiMax,max_eq_right]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hz hc (odds_pos hs').le
    (by norm_num)) hp.le]

theorem odds_wide (hs : 8 ≤ s) :
    154/100 ≤ odds s ∧ 171/100-136/100*p s ≤ odds s ∧
      5/3 ≤ (1+p s)*odds s ∧ (1+p s)*odds s ≤ 7/4 ∧
      odds s/2 ≤ 1-2*p (s+1) := by
  have hs' : 3 ≤ s := by omega
  have hp := (probs hs').1
  have hg : p s ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  obtain ⟨hl,_,hu,_,hx,_⟩ := LogComparison.simple_ranges (by omega : 4 ≤ s)
  refine ⟨by linarith,by linarith,hx.le,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hu.le (by positivity : 0 ≤ 1+p s)
    nlinarith only [hh,sq_nonneg (p s-1/8),hg]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+p s)).mp
  nlinarith only [p_mul hs',mul_le_mul_of_nonneg_left hu.le (by positivity : 0 ≤ 1+p s),
    sq_nonneg (p s-1/8),hg]

namespace Table

theorem joint_indicator (hs : 3 ≤ s) (V : Edge) (P Q : Edge → Prop)
    (h : ∀ A ⊆ V, P A → ¬Q A) :
    let z := p (s+1)
    let g := p s
    let κ := prob (s+1) V P
    κ*prob (s+1) V Q - g*(1+g)*Real.sqrt κ/4 ≤
      pair z V (fun A => flag (P A)) (disjointAvg g V (fun A => flag (Q A))) := by
  let f := fun A => flag (P A)
  let k := fun A => flag (Q A)
  let z := p (s+1)
  let g := p s
  have hp := (prob_bounds (by omega : 3 ≤ s+1) V P).1
  have hq := (prob_bounds (by omega : 3 ≤ s+1) V Q).1
  obtain ⟨hz,hz',hgz,hg,hg'⟩ := conditional_bias hs
  have hfk : pair z V f k = 0 := by
    refine (bern_congr ?_).trans (bern_const ..)
    intro A ha
    by_cases hh : P A
    · exact mul_eq_zero_of_right _ (flag_not _ (h A ha hh))
    exact mul_eq_zero_of_left (flag_not _ hh) _
  have hid (R : Edge → Prop) :
      pair z V (fun A => flag (R A)) (fun A => flag (R A)) = prob (s+1) V R :=
    bern_congr fun A _ => by by_cases hh : R A <;> simp [flag,hh]
  have hvar : variance z V k ≤ 1/4 := by
    rw [variance,show pair z V k k = _ from hid Q]
    change prob (s+1) V Q - prob (s+1) V Q ^ 2 ≤ 1/4
    nlinarith [sq_nonneg (prob (s+1) V Q-1/2)]
  have hb := (abs_le.mp (centered_cmp hz hz' hgz hg.le hg' V f k)).1
  rw [hfk,mul_zero,add_zero,show pair z V f f = _ from hid P] at hb
  have hl : Real.sqrt (prob (s+1) V P * (width g ^ 2 * variance z V k)) ≤
      width g * Real.sqrt (prob (s+1) V P)/2 := by
    have hw : 0 ≤ width g := by unfold width g; positivity
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,mul_pow,Real.sq_sqrt hp]
    linarith only [mul_le_mul_of_nonneg_left hvar (mul_nonneg hp (sq_nonneg (width g)))]
  have hm : 0 ≤ Cube.midpoint g := div_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hg')) (by norm_num)
  have hm' := mul_nonneg (mul_nonneg hm hp) hq
  unfold prob Cube.midpoint width at *
  dsimp only [z,g,f,k] at *
  linarith only [hb,hl,hm']

end Table
end
end FixT
