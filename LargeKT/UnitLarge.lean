module

public import LargeKT.UnitDiscrete

/-! Upper half of the compact coordinate interval: the no-large-jump event. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

namespace LargeKT.Canonical

noncomputable section

theorem add_event (P Q : ProbabilityMeasure ℝ) {A B C : Set ℝ} (hC : MeasurableSet C)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ C) :
    (P : Measure ℝ).real A * (Q : Measure ℝ).real B ≤ (addLaw P Q : Measure ℝ).real C := by
  rw [← measureReal_prod_prod, addLaw, Measure.coe_toProbabilityMeasure, Measure.conv,
    Measure.real, Measure.real, Measure.map_apply (by fun_prop) hC]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p hp => h p.1 hp.1 p.2 hp.2)

private theorem single_jump (x l : ℝ) (hl : 0 ≤ l) :
    ∃ P : ProbabilityMeasure ℝ,
      (∀ u, charFun (P : Measure ℝ) u = Complex.exp ((l : ℂ)*raw u x)) ∧
      Real.exp (-l) ≤ (P : Measure ℝ).real (Set.Iic (-(l*x))) := by
  let Y := (poissonMeasure l.toNNReal).map (Nat.cast : ℕ → ℝ)
  let P := (Y.map (fun a => x*a)).map (fun a => a + -(l*x))
  refine ⟨P.toProbabilityMeasure, ?_, ?_⟩
  · intro u
    rw [Measure.coe_toProbabilityMeasure]
    unfold P Y
    rw [charFun_map_add_const, charFun_map_mul, charFun_map_cast_poissonMeasure,
      ← Complex.exp_add, Real.inner_apply, Real.coe_toNNReal _ hl]
    unfold raw
    push_cast
    ring_nf
  · rw [Measure.coe_toProbabilityMeasure]
    unfold P Y
    rw [Measure.real, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_apply (by fun_prop) measurableSet_Iic]
    have h : Real.exp (-l) = (poissonMeasure l.toNNReal).real {0} := by
      rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hl]
      simp
    rw [h]
    refine measureReal_mono ?_
    intro n hn
    simp [Set.mem_singleton_iff.mp hn]

private theorem finite_jump_sum {I : Type*} (S : Finset I) (x l : I → ℝ)
    (hl : ∀ i ∈ S, 0 ≤ l i) :
    ∃ P : ProbabilityMeasure ℝ,
      (∀ u, charFun (P : Measure ℝ) u = Complex.exp (∑ i ∈ S, (l i : ℂ)*raw u (x i))) ∧
      Real.exp (-(∑ i ∈ S, l i)) ≤ (P : Measure ℝ).real (Set.Iic (-(∑ i ∈ S, l i*x i))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨(Measure.dirac (0:ℝ)).toProbabilityMeasure, by simp [charFun_dirac], ?_⟩
    simp [Measure.real]
  | insert i S hi ih =>
    obtain ⟨P,hP,hpl⟩ := ih (fun _ h => hl _ (mem_insert_of_mem h))
    obtain ⟨Q,hQ,hql⟩ := single_jump (x i) (l i) (hl i (mem_insert_self ..))
    refine ⟨addLaw Q P, ?_, ?_⟩
    · intro u
      rw [addLaw_characteristic, hP, hQ, ← Complex.exp_add, sum_insert hi]
    · rw [sum_insert hi, sum_insert hi, neg_add, Real.exp_add]
      refine (mul_le_mul hql hpl (Real.exp_pos _).le measureReal_nonneg).trans
        (add_event Q P measurableSet_Iic ?_)
      intro a ha b hb
      rw [Set.mem_Iic] at ha hb ⊢
      linarith

private theorem large_cost_lower {x : ℝ} (hx : 1 ≤ x) : unitCost x ≤ 2 * (x-1) := by
  have hE : jumpEnergy x = x := by
    rw [jumpEnergy, abs_of_pos (zero_lt_one.trans_le hx), min_eq_right (by nlinarith)]
  rw [unitCost, hE, unitTest, abs_of_nonneg (sub_nonneg.mpr hx)]
  rcases le_total x 2 with h | h
  · rw [min_eq_right (by linarith)]
    nlinarith
  · rw [min_eq_left (by linarith)]
    linarith

private theorem discrete_large {V D : ℝ} {P : ProbabilityMeasure ℝ}
    (d : Discrete (1/2) 1 V D P) :
    Real.exp (-V + D/2) ≤ (P : Measure ℝ).real (Set.Iic (-V)) := by
  have hx (i : Coord) (hi : i ∈ d.S) : 1 ≤ d.x i := by
    obtain ⟨hp, he, _⟩ := d.bounds i hi
    change 1/2 < d.x i / (1+|d.x i|) at he
    rw [abs_of_pos hp, lt_div_iff₀ (by positivity)] at he
    linarith
  have h1 : (∑ i ∈ d.S, d.l i * d.x i) = V := by
    refine (sum_congr rfl ?_).trans d.total
    intro i hi
    have h := hx i hi
    rw [jumpEnergy, abs_of_pos (zero_lt_one.trans_le h), min_eq_right (by nlinarith)]
  have h2 : D ≤ 2 * (V - ∑ i ∈ d.S, d.l i) := by
    conv_lhs => rw [← d.loss]
    conv_rhs => rhs; lhs; rw [← h1]
    rw [← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (large_cost_lower (hx i hi)) (d.nonneg i hi)]
  obtain ⟨Q,hQ,hbound⟩ := finite_jump_sum d.S d.x d.l d.nonneg
  have he : Q = P := ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun
    (funext fun u => (hQ u).trans (d.char u).symm))
  rw [he, h1] at hbound
  exact (Real.exp_le_exp.mpr (by linarith)).trans hbound

/-- The drift endpoint at infinity is included in this bound. -/
theorem large_jump_atom {η : EnergyMeasure} {P : ProbabilityMeasure ℝ}
    (hη : ∀ᵐ y ∂(η : Measure Coord), y.val ∈ Set.Icc (1/2:ℝ) 1) (hP : Law η 0 P) :
    Real.exp (-energy η + unitLoss η/2) ≤ (P : Measure ℝ).real (Set.Iic (-energy η)) := by
  obtain ⟨Q,D,hQ,hD,hdis⟩ := discrete_approx (by norm_num) le_rfl (by norm_num) hη hP
  have hlim := ((tendsto_const_nhds (x := -energy η)).add (hD.div_const 2)).rexp
  have h := closed_bound_transfer (S := Set.Iic (-energy η)) isClosed_Iic hQ hlim
    (tendsto_const_nhds (x := (1:ℝ))) (fun _ => zero_le_one)
    (fun j => by simpa only [mul_one] using discrete_large (hdis j).some)
  rwa [mul_one] at h

end

end LargeKT.Canonical

