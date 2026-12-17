module

public import LargeKT.UnitTransfer

/-!
# Approximation in two half-intervals

Keeping total canonical mass fixed allows both endpoint atoms to be approximated
with ordinary finite positive jumps. The Gaussian atom uses small positive jumps.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset
open scoped NNReal

namespace LargeKT.Canonical

noncomputable section

private theorem discrete_maps (η : EnergyMeasure) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) (hs : ∀ᵐ y ∂(η : Measure Coord), y.val ∈ Set.Icc a b) :
    ∃ f : ℕ → SimpleFunc Coord Coord, (∀ n, ∀ z ∈ (f n).range, z.val ∈ Set.Ioo a b) ∧
      Tendsto (fun n => η.map (f n)) atTop (𝓝 η) := by
  let g := SimpleFunc.approxOn (id : Coord → Coord) measurable_id Set.univ (coord 0) (Set.mem_univ _)
  have hg (y : Coord) : Tendsto (fun n => g n y) atTop (𝓝 y) :=
    SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ (coord 0)) (by simp : id y ∈ closure Set.univ)
  let ε := fun n : ℕ => (1 : ℝ) / (n+1)
  let z := fun (n : ℕ) (y : Coord) =>
    (1-ε n)*min b (max a y.val) + ε n * ((a+b)/2)
  have hz (n : ℕ) (y : Coord) : z n y ∈ Set.Ioo a b := by
    have he : 0 < ε n := by unfold ε; positivity
    have he' : ε n ≤ 1 := by unfold ε; rw [div_le_one (by positivity)]; simp
    have h1 := mul_le_mul_of_nonneg_left (le_min hab.le (le_max_left a y.val)) (sub_nonneg.mpr he')
    have h2 := mul_le_mul_of_nonneg_left (min_le_left b (max a y.val)) (sub_nonneg.mpr he')
    have h3 := mul_lt_mul_of_pos_left hab he
    unfold z
    exact ⟨by linarith, by linarith⟩
  let c := fun (n : ℕ) (y : Coord) => (⟨z n y, show z n y ∈ Coord from
    ⟨by linarith [(hz n y).1], by linarith [(hz n y).2]⟩⟩ : Coord)
  let f := fun n => (g n).map (c n)
  have hlim (y : Coord) (hy : y.val ∈ Set.Icc a b) : Tendsto (fun n => f n y) atTop (𝓝 y) := by
    have h1 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (tendsto_const_nhds (x := b)).min
      ((tendsto_const_nhds (x := a)).max (tendsto_subtype_rng.mp (hg y)))
    rw [max_eq_right hy.1, min_eq_right hy.2] at h2
    apply tendsto_subtype_rng.mpr
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using!
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul h2).add (h1.mul_const ((a+b)/2))
  refine ⟨f, ?_, ?_⟩
  · intro n x hx
    obtain ⟨y, rfl⟩ := SimpleFunc.mem_range.mp hx
    exact hz n (g n y)
  · apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro G
    have h := tendsto_integral_of_dominated_convergence (μ := (η : Measure Coord))
      (F := fun n y => G (f n y)) (f := fun y => G y) (fun _ => ‖G‖)
      (fun n => (G.continuous.measurable.comp (f n).measurable).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun y => G.norm_coe_le_norm _)
      (hs.mono fun y hy => (G.continuous.tendsto y).comp (hlim y hy))
    apply h.congr
    intro n
    rw [FiniteMeasure.toMeasure_map, integral_map (f n).measurable.aemeasurable
      G.continuous.aestronglyMeasurable]

private theorem map_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (η : EnergyMeasure) (f : SimpleFunc Coord Coord)
    (g : Coord → G) (hg : Continuous g) :
    ∫ y, g y ∂(η.map f : Measure Coord) =
      ∑ z ∈ f.range, ((η : Measure Coord).real (f ⁻¹' {z})) • g z := by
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
  rw [FiniteMeasure.toMeasure_map, integral_map f.measurable.aemeasurable hg.aestronglyMeasurable]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun z _ => hwi z)]
  exact sum_congr rfl fun z _ => integral_indicator_const _ (hmeas z)

private def jumpSize (y : Coord) := y.val / (1-|y.val|)

private theorem coord_jump {y : Coord} (h : y.val ∈ Set.Ioo (0:ℝ) 1) :
    0 < jumpSize y ∧ coord (jumpSize y) = y := by
  have hy : |y.val| < 1 := by rw [abs_of_pos h.1]; exact h.2
  have hp := sub_pos.mpr hy
  refine ⟨div_pos h.1 hp, Subtype.ext ?_⟩
  change y.val / (1-|y.val|) / (1 + |y.val / (1-|y.val|)|) = y.val
  rw [abs_div, abs_of_pos hp]
  have he : 1 + |y.val| / (1-|y.val|) = 1/(1-|y.val|) := by field_simp; ring
  rw [he, div_div_div_cancel_right₀ hp.ne', div_one]


structure Discrete (a b V D : ℝ) (P : ProbabilityMeasure ℝ) where
  S : Finset Coord
  x : Coord → ℝ
  l : Coord → ℝ
  bounds : ∀ y ∈ S, 0 < x y ∧ (coord (x y)).val ∈ Set.Ioo a b
  nonneg : ∀ y ∈ S, 0 ≤ l y
  total : ∑ y ∈ S, l y * jumpEnergy (x y) = V
  loss : ∑ y ∈ S, l y * unitCost (x y) = D
  char : ∀ u : ℝ, charFun (P : Measure ℝ) u =
    Complex.exp (∑ y ∈ S, ((l y : ℂ)*raw u (x y)))

private theorem discrete_law (η : EnergyMeasure) (f : SimpleFunc Coord Coord)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hf : ∀ z ∈ f.range, z.val ∈ Set.Ioo a b) {P : ProbabilityMeasure ℝ}
    (hp : Law (η.map f) 0 P) :
    Nonempty (Discrete a b (energy η) (unitLoss (η.map f)) P) := by
  let m := fun z : Coord => (η : Measure Coord).real (f ⁻¹' {z})
  let l := fun z => m z / jumpEnergy (jumpSize z)
  have hz (z : Coord) (hz : z ∈ f.range) : 0 < jumpSize z ∧ coord (jumpSize z) = z :=
    coord_jump ⟨ha.trans_lt (hf z hz).1, (hf z hz).2.trans_le hb⟩
  have hm (z : Coord) (h : z ∈ f.range) : l z * jumpEnergy (jumpSize z) = m z := by
    have hx := (hz z h).1
    exact div_mul_cancel₀ _ (lt_min (sq_pos_of_pos hx) (abs_pos.mpr hx.ne')).ne'
  refine ⟨⟨f.range, jumpSize, l, fun z h => ⟨(hz z h).1, by rw [(hz z h).2]; exact hf z h⟩,
    fun z _ => div_nonneg measureReal_nonneg (jumpEnergy_nonneg _), ?_, ?_, ?_⟩⟩
  · have heq := map_integral η f (fun _ => (1 : ℝ)) continuous_const
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real, FiniteMeasure.toMeasure_map,
      Measure.map_apply f.measurable MeasurableSet.univ, Set.preimage_univ] at heq
    rw [energy_real]
    exact (sum_congr rfl hm).trans heq.symm
  · rw [unitLoss, map_integral η f gapTest gapTest_continuous]
    refine sum_congr rfl ?_
    intro z h
    rw [unitCost, ← mul_assoc, hm z h, smul_eq_mul]
    congr 1
    exact (gapTest_coord (jumpSize z)).symm.trans (congrArg gapTest (hz z h).2)
  · intro u
    rw [hp u, characteristic, map_integral η f (exponentKernel u) (kernel_continuous u)]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, sub_self, mul_zero, add_zero]
    congr 1
    refine sum_congr rfl ?_
    intro z h
    rw [Complex.real_smul, ← kernel_finite]
    change (m z : ℂ) * exponentKernel u z =
      (l z : ℂ) * ((jumpEnergy (jumpSize z) : ℂ) * exponentKernel u (coord (jumpSize z)))
    rw [← mul_assoc, ← Complex.ofReal_mul, hm z h, (hz z h).2]

theorem discrete_approx {η : EnergyMeasure} {a b : ℝ} {P : ProbabilityMeasure ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hs : ∀ᵐ y ∂(η : Measure Coord), y.val ∈ Set.Icc a b) (hP : Law η 0 P) :
    ∃ (Q : ℕ → ProbabilityMeasure ℝ) (D : ℕ → ℝ), Tendsto Q atTop (𝓝 P) ∧
      Tendsto D atTop (𝓝 (unitLoss η)) ∧ ∀ j, Nonempty (Discrete a b (energy η) (D j) (Q j)) := by
  obtain ⟨f,hf,hlim⟩ := discrete_maps η ha hb hab hs
  choose Q hQ using fun n => internal_law (η.map (f n))
  refine ⟨Q, _, ?_, tendsto_unitLoss hlim, fun j => discrete_law η _ ha hb (hf j) (hQ j)⟩
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro u
  rw [hP]
  exact (characteristic_tendsto hlim tendsto_const_nhds u).congr fun j => (hQ j u).symm

private theorem discrete_small {V D : ℝ} {P : ProbabilityMeasure ℝ}
    (d : Discrete 0 (1/2) V D P) (hV : V ≤ 1) : Horizon P V D 0 := by
  have hx (i : Coord) (hi : i ∈ d.S) : 0 < d.x i ∧ d.x i ≤ 1 := by
    obtain ⟨hp, _, he⟩ := d.bounds i hi
    change d.x i / (1+|d.x i|) < 1/2 at he
    rw [abs_of_pos hp, div_lt_iff₀ (by positivity)] at he
    exact ⟨hp, by linarith⟩
  have hj (i : Coord) (hi : i ∈ d.S) : jumpEnergy (d.x i) = d.x i^2 := by
    obtain ⟨hp,he⟩ := hx i hi
    rw [jumpEnergy, abs_of_pos hp, min_eq_left (by nlinarith)]
  have hl (i : Coord) (hi : i ∈ d.S) : unitCost (d.x i) = d.x i^2*(1-d.x i) := by
    obtain ⟨hp,he⟩ := hx i hi
    rw [unitCost, hj i hi, unitTest, abs_of_nonpos (sub_nonpos.mpr he), min_eq_right (by linarith)]
    ring
  have h1 : (∑ i ∈ d.S, d.l i * d.x i ^ 2) = V :=
    (sum_congr rfl fun i hi => by rw [hj i hi]).trans d.total
  have h2 : (∑ i ∈ d.S, d.l i * d.x i ^ 2 * (1-d.x i)) = D :=
    (sum_congr rfl fun i hi => by rw [hl i hi, mul_assoc]).trans d.loss
  have h := finite_horizon d.S d.x d.l hx d.nonneg (h1.trans_le hV) d.char
  rwa [h1,h2] at h

/-- Small jumps, including a possible Gaussian part, satisfy the finite horizon bound. -/
theorem bounded_jump_horizon {η : EnergyMeasure} {P : ProbabilityMeasure ℝ}
    (hη : ∀ᵐ y ∂(η : Measure Coord), y.val ∈ Set.Icc (0:ℝ) (1/2))
    (hV : energy η ≤ 1) (hP : Law η 0 P) : Horizon P (energy η) (unitLoss η) 0 := by
  obtain ⟨Q,D,hQ,hD,hdis⟩ := discrete_approx (by norm_num) (by norm_num) (by norm_num) hη hP
  refine horizon_limit (energy_nonneg η) hQ hD tendsto_const_nhds ?_
  intro j
  exact discrete_small (hdis j).some hV

end

end LargeKT.Canonical

