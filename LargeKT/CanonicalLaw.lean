module

public import LargeKT.Canonical
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! Construction of the canonical law by finite Poisson sums and weak approximation. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

private theorem finite_coordinate {y : Coord} (hy : |y.val| < 1) : ∃ x, coord x = y := by
  have hp := sub_pos.mpr hy
  refine ⟨y.val / (1-|y.val|), Subtype.ext ?_⟩
  change y.val / (1-|y.val|) / (1 + |y.val / (1-|y.val|)|) = y.val
  rw [abs_div, abs_of_pos hp]
  have h : 1 + |y.val| / (1-|y.val|) = 1/(1-|y.val|) := by field_simp; ring
  rw [h, div_div_div_cancel_right₀ hp.ne', div_one]

/-- A single atom corresponds to a drift, Gaussian component, or compensated Poisson jump. -/
theorem atom_characteristic (m : ℝ≥0) (y : Coord) :
    ∃ P : ProbabilityMeasure ℝ, ∀ u : ℝ, charFun (P : Measure ℝ) u =
      Complex.exp ((m : ℂ) * exponentKernel u y) := by
  rcases (abs_le.mpr y.property).eq_or_lt with hy | hy
  · refine ⟨(Measure.dirac (-(m : ℝ) * y.val)).toProbabilityMeasure, fun u => ?_⟩
    rw [Measure.coe_toProbabilityMeasure, charFun_dirac, Real.inner_apply]
    simp only [exponentKernel, outerPart, scaledOscillation, hy]
    norm_num
    ring_nf
  obtain ⟨x, rfl⟩ := finite_coordinate hy
  by_cases hx : x = 0
  · subst x
    refine ⟨(gaussianReal 0 m).toProbabilityMeasure, fun u => ?_⟩
    rw [Measure.coe_toProbabilityMeasure, charFun_gaussianReal, kernel_gaussian]
    push_cast
    ring_nf
  have hp : 0 < jumpEnergy x := lt_min (sq_pos_of_ne_zero hx) (abs_pos.mpr hx)
  let l := ((m : ℝ) / jumpEnergy x).toNNReal
  let Y := (poissonMeasure l).map (Nat.cast : ℕ → ℝ)
  let P := (Y.map (fun a => x*a)).map (fun a => a + -((l : ℝ)*x))
  refine ⟨P.toProbabilityMeasure, fun u => ?_⟩
  have hl : (l : ℝ) * jumpEnergy x = m := by
    rw [show (l : ℝ) = _ from Real.coe_toNNReal _ (div_nonneg m.property hp.le),
      div_mul_cancel₀ _ hp.ne']
  rw [Measure.coe_toProbabilityMeasure]
  unfold P Y
  rw [charFun_map_add_const, charFun_map_mul, charFun_map_cast_poissonMeasure,
    ← Complex.exp_add, Real.inner_apply]
  have hl' : (l : ℂ) * (jumpEnergy x : ℂ) = m := by exact_mod_cast hl
  rw [← hl', mul_assoc, kernel_finite]
  unfold raw
  push_cast
  ring_nf

def addLaw (P Q : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ((P : Measure ℝ) ∗ (Q : Measure ℝ)).toProbabilityMeasure

theorem addLaw_characteristic (P Q : ProbabilityMeasure ℝ) (u : ℝ) :
    charFun (addLaw P Q : Measure ℝ) u =
      charFun (P : Measure ℝ) u * charFun (Q : Measure ℝ) u := charFun_conv u

private theorem finite_characteristic (S : Finset Coord) (m : Coord → ℝ≥0) :
    ∃ P : ProbabilityMeasure ℝ, ∀ u : ℝ, charFun (P : Measure ℝ) u =
      Complex.exp (∑ y ∈ S, (m y : ℂ) * exponentKernel u y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨(Measure.dirac (0 : ℝ)).toProbabilityMeasure, fun u => ?_⟩
    simp [charFun_dirac]
  | insert y S hy ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ⟩ := atom_characteristic (m y) y
    refine ⟨addLaw Q P, fun u => ?_⟩
    rw [addLaw_characteristic, hP, hQ, ← Complex.exp_add, Finset.sum_insert hy]


private theorem simple_integral (η : EnergyMeasure) (f : SimpleFunc Coord Coord) (g : Coord → ℂ) :
    ∫ y, g (f y) ∂(η : Measure Coord) =
      ∑ z ∈ f.range, (η (f ⁻¹' {z}) : ℂ) * g z := by
  classical
  let w := fun z => (f ⁻¹' {z}).indicator (fun _ => g z)
  have hmeas (z : Coord) : MeasurableSet (f ⁻¹' {z}) := f.measurable (measurableSet_singleton z)
  have heq (y : Coord) : g (f y) = ∑ z ∈ f.range, w z y := by
    rw [Finset.sum_eq_single_of_mem (f y) (f.mem_range_self y)]
    · simp [w]
    · intro z _ hne
      simp [w, Ne.symm hne]
  have hwi (z : Coord) : Integrable (w z) (η : Measure Coord) :=
    (integrable_const _).indicator (hmeas z)
  simp_rw [heq]
  rw [integral_finsetSum _ (fun z _ => hwi z)]
  refine Finset.sum_congr rfl ?_
  intro z _
  unfold w
  rw [integral_indicator_const _ (hmeas z), Complex.real_smul,
    Measure.real, ← η.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]

/-- Construct an internal law for any finite canonical measure by approximating the identity
    on the compact coordinate interval with finite-valued measurable maps. -/
theorem internal_law (η : EnergyMeasure) : ∃ P : ProbabilityMeasure ℝ, Law η 0 P := by
  let f := SimpleFunc.approxOn (id : Coord → Coord) measurable_id Set.univ (coord 0) (Set.mem_univ _)
  have hf (y : Coord) : Tendsto (fun n => f n y) atTop (𝓝 y) :=
    SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ (coord 0)) (by simp : id y ∈ closure Set.univ)
  choose P hP using fun n => finite_characteristic (f n).range (fun z => η (f n ⁻¹' {z}))
  have hc (u : ℝ) : Tendsto (fun n => charFun (P n : Measure ℝ) u -
      characteristic η 0 u) atTop (𝓝 0) := by
    let K : C(Coord, ℂ) := ⟨exponentKernel u, kernel_continuous u⟩
    have hint : Tendsto (fun n => ∫ y, exponentKernel u (f n y) ∂(η : Measure Coord))
        atTop (𝓝 (∫ y, exponentKernel u y ∂(η : Measure Coord))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖K‖)
        (fun n => ((kernel_continuous u).measurable.comp (f n).measurable).aestronglyMeasurable)
        (integrable_const _)
        (fun n => Eventually.of_forall fun y => K.norm_coe_le_norm (f n y))
        (Eventually.of_forall fun y => ?_)
      exact ((kernel_continuous u).tendsto y).comp (hf y)
    apply tendsto_sub_nhds_zero_iff.mpr
    simp only [characteristic, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
      sub_self, mul_zero, add_zero]
    refine hint.cexp.congr ?_
    intro n
    rw [hP n, simple_integral η (f n)]
  obtain ⟨P₀, h, _⟩ := law_limit (P := P) (η := fun _ => η) (r := fun _ => 0)
    tendsto_const_nhds tendsto_const_nhds hc
  exact ⟨P₀, h⟩

def poissonLaw (r : ℝ) : ProbabilityMeasure ℝ :=
  (((poissonMeasure Barrier.intensity.toNNReal).map (Nat.cast : ℕ → ℝ)).map
    (fun x => -r * x)).toProbabilityMeasure

theorem poisson_law (r : ℝ) : Law 0 r (poissonLaw r) := by
  intro u
  rw [poissonLaw, Measure.coe_toProbabilityMeasure, charFun_map_mul,
    charFun_map_cast_poissonMeasure, characteristic, FiniteMeasure.toMeasure_zero, integral_zero_measure,
    zero_add, Real.coe_toNNReal _ Barrier.intensity_pos.le]
  push_cast
  rfl

theorem law_add_poisson {η : EnergyMeasure} {P : ProbabilityMeasure ℝ} (hP : Law η 0 P) (r : ℝ) :
    Law η r (addLaw P (poissonLaw r)) := by
  intro u
  rw [addLaw_characteristic, hP, poisson_law r, characteristic, characteristic, characteristic,
    FiniteMeasure.toMeasure_zero, integral_zero_measure, zero_add]
  simp [Complex.exp_add]

theorem law_exists (η : EnergyMeasure) (r : ℝ) : ∃ P : ProbabilityMeasure ℝ, Law η r P := by
  obtain ⟨P, hp⟩ := internal_law η
  exact ⟨_, law_add_poisson hp r⟩

theorem law_unique {η : EnergyMeasure} {r : ℝ} {P P' : ProbabilityMeasure ℝ}
    (h : Law η r P) (h' : Law η r P') : P = P' :=
  ProbabilityMeasure.toMeasure_injective <| Measure.ext_of_charFun <|
    funext fun u => (h u).trans (h' u).symm


theorem poisson_failure : failure (poissonLaw 1) = Real.exp (-1) := by
  let rate := Barrier.intensity.toNNReal
  have he : (fun n : ℕ => (-(1:ℝ)) * n) ⁻¹' Set.Iio 0 = ({0} : Set ℕ)ᶜ := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  have hval : ((poissonLaw 1 : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Iio 0) =
      poissonMeasure rate ({0} : Set ℕ)ᶜ := by
    rw [poissonLaw, Measure.coe_toProbabilityMeasure, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_apply (by fun_prop) measurableSet_Iio]
    exact congrArg (poissonMeasure rate) he
  rw [failure, Measure.real, hval, ← Measure.real, measureReal_compl (measurableSet_singleton _),
    probReal_univ, poissonMeasure_real_singleton]
  have ha : (rate : ℝ) = Barrier.intensity := Real.coe_toNNReal _ Barrier.intensity_pos.le
  have hpos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [ha, Barrier.intensity, neg_neg, Real.exp_log hpos]
  simp

private theorem poisson_atom_pos (n : ℕ) :
    0 < (poissonLaw 1 : Measure ℝ) {-(n : ℝ)} := by
  rw [poissonLaw, Measure.coe_toProbabilityMeasure, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hsub : ({n} : Set ℕ) ⊆ ((fun x : ℝ => -(1:ℝ)*x) ∘ (Nat.cast : ℕ → ℝ)) ⁻¹' {-(n : ℝ)} := by
    intro m hm
    simp [Set.mem_singleton_iff.mp hm]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have h := poissonMeasure_real_singleton_pos n (Real.toNNReal_pos.mpr Barrier.intensity_pos)
  exact (ENNReal.toReal_pos_iff.mp h).1

/-- An independent Poisson variable can exceed any finite upper bound on the internal
variable. -/
theorem failure_pos {η : EnergyMeasure} {P : ProbabilityMeasure ℝ} (hP : Law η 1 P) :
    0 < failure P := by
  obtain ⟨X, hX⟩ := internal_law η
  have hsome : ∃ n : ℕ, 0 < (X : Measure ℝ) (Set.Iio (n : ℝ)) := by
    by_contra! hc
    have h := measure_iUnion_null (μ := (X : Measure ℝ)) (s := fun n : ℕ => Set.Iio (n : ℝ))
      (fun n => nonpos_iff_eq_zero.mp (hc n))
    have he : (⋃ n : ℕ, Set.Iio (n : ℝ)) = Set.univ :=
      Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (exists_nat_gt x))
    rw [he, measure_univ] at h
    exact one_ne_zero h
  obtain ⟨n, hn⟩ := hsome
  rw [law_unique hP (law_add_poisson hX 1)]
  unfold failure
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [addLaw, Measure.coe_toProbabilityMeasure, Measure.conv, Measure.map_apply
    (by fun_prop) measurableSet_Iio]
  have hsub : (Set.Iio (n : ℝ) ×ˢ ({-(n : ℝ)} : Set ℝ)) ⊆
      (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iio 0 := by
    rintro ⟨x,y⟩ ⟨hx, hy⟩
    change x < (n : ℝ) at hx
    change y = -(n : ℝ) at hy
    change x + y < 0
    linarith
  refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero hn.ne' (poisson_atom_pos n).ne')

end

end LargeKT.Canonical

