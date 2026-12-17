module

public import LargeKT.ContactWindows

/-! Exponential integrability of canonical laws with bounded physical jumps. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

def BoundedJumps (η : EnergyMeasure) (M : ℝ) : Prop :=
  ∀ᵐ y ∂(η : Measure Coord), |y.val| < 1 ∧ |physical y| ≤ M

def Exponential (P : ProbabilityMeasure ℝ) : Prop :=
  ∀ t : ℝ, Integrable (fun x => Real.exp (t*x)) (P : Measure ℝ)

theorem real_mgf_sum (P Q : ProbabilityMeasure ℝ) (t : ℝ) :
    mgf id (addLaw P Q : Measure ℝ) t = mgf id (P : Measure ℝ) t * mgf id (Q : Measure ℝ) t := by
  rw [mgf, addLaw, Measure.coe_toProbabilityMeasure, Measure.conv,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq, mul_add, Real.exp_add]
  exact integral_prod_mul (μ := (P:Measure ℝ)) (ν := (Q:Measure ℝ))
    (fun x => Real.exp (t*x)) (fun x => Real.exp (t*x))

theorem Exponential.addLaw {P Q : ProbabilityMeasure ℝ} (hP : Exponential P) (hQ : Exponential Q) :
    Exponential (Canonical.addLaw P Q) := by
  intro t
  apply (mgf_pos_iff (X := id)).mp
  rw [real_mgf_sum]
  exact mul_pos (mgf_pos_iff.mpr (hP t)) (mgf_pos_iff.mpr (hQ t))

theorem poisson_real_mgf (r : ℝ≥0) (t : ℝ) :
    (∫ n : ℕ, Real.exp (t*n) ∂poissonMeasure r) = Real.exp (r * (Real.exp t - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = Real.exp (-(r : ℝ)) * ∑' n : ℕ, ((r : ℝ)*Real.exp t)^n / n.factorial := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [smul_eq_mul, mul_pow, ← Real.exp_nat_mul, mul_comm t]
      ring
    _ = _ := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*Real.exp t)).tsum_eq, ← Real.exp_eq_exp_ℝ,
        ← Real.exp_add]
      congr 1
      ring

theorem poisson_exponential (r : ℝ) : Exponential (poissonLaw r) := by
  intro t
  apply (mgf_pos_iff (X := id)).mp
  rw [mgf, poissonLaw, Measure.coe_toProbabilityMeasure,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq, ← mul_assoc]
  rw [poisson_real_mgf]
  exact Real.exp_pos _

private def control (M t : ℝ) :=
  (1 + Real.exp (|t| * M) + |t| * M) * (1 + t^2) * (1 + M)

private theorem control_lower {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : t^2 ≤ control M t := by
  have h : 1 ≤ 1 + Real.exp (|t| * M) + |t| * M :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)
  exact le_trans (by linarith : t^2 ≤ 1+t^2)
    ((le_mul_of_one_le_left (by positivity) h).trans
      (le_mul_of_one_le_right (by positivity) (by linarith)))

private theorem control_exp {M x : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) (t : ℝ) :
    Real.exp (t*x) - 1 - t*x ≤ control M t * jumpEnergy x := by
  let L := 1 + Real.exp (|t| * M) + |t| * M
  have hL : 1 ≤ L := le_add_of_le_of_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
    (mul_nonneg (abs_nonneg _) hM)
  have h1 : Real.exp (t*x) - 1 - t*x ≤ L*(t*x)^2 := by
    rcases le_total |t*x| 1 with h | h
    · have hh := Real.norm_exp_sub_one_sub_id_le (x := t*x) (by rwa [Real.norm_eq_abs])
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at hh
      exact (le_abs_self _).trans (hh.trans (le_mul_of_one_le_left (sq_nonneg _) hL))
    · have h2 : |t*x| ≤ |t| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      have h3 := Real.exp_le_exp.mpr ((le_abs_self _).trans h2)
      refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hL) ((one_le_sq_iff_one_le_abs _).mpr h))
      unfold L
      linarith [neg_le_abs (t*x)]
  have h2 : x^2 ≤ (1+M)*jumpEnergy x := by
    rw [jumpEnergy]
    rcases le_total (x^2) |x| with h | h
    · rw [min_eq_left h]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    · rw [min_eq_right h]
      nlinarith [sq_abs x, abs_nonneg x]
  rw [mul_pow, ← mul_assoc] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ L * t^2 from mul_nonneg (by linarith) (sq_nonneg _))
  have h4 := mul_le_mul_of_nonneg_right (by linarith : t^2 ≤ 1 + t^2)
    (mul_nonneg (mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ 1+M by linarith)) (jumpEnergy_nonneg x))
  change _ ≤ L * (1+t^2) * (1+M) * jumpEnergy x
  linarith only [h1,h3,h4]


private theorem one_control {M x : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) (m : ℝ≥0) (t : ℝ) :
    ∃ P : ProbabilityMeasure ℝ, (∀ u : ℝ, charFun (P : Measure ℝ) u =
      Complex.exp ((m : ℂ) * exponentKernel u (coord x))) ∧
      0 < mgf id (P : Measure ℝ) t ∧ mgf id (P : Measure ℝ) t ≤ Real.exp (control M t * m) := by
  by_cases h : x = 0
  · subst x
    refine ⟨(gaussianReal 0 m).toProbabilityMeasure, ?_, ?_⟩
    · intro u
      rw [Measure.coe_toProbabilityMeasure, charFun_gaussianReal, kernel_gaussian]
      push_cast
      ring_nf
    simp only [Measure.coe_toProbabilityMeasure, mgf_id_gaussianReal, zero_mul, zero_add]
    refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
    linarith only [mul_le_mul_of_nonneg_right (control_lower hM t)
      (by positivity : (0:ℝ) ≤ m), mul_nonneg (by positivity : (0:ℝ) ≤ m) (sq_nonneg t)]
  have hp : 0 < jumpEnergy x := lt_min (sq_pos_of_ne_zero h) (abs_pos.mpr h)
  let l := ((m : ℝ) / jumpEnergy x).toNNReal
  have hl : (l : ℝ) * jumpEnergy x = m := by
    rw [show (l : ℝ) = _ from Real.coe_toNNReal _ (div_nonneg m.property hp.le),
      div_mul_cancel₀ _ hp.ne']
  let Y := (poissonMeasure l).map (Nat.cast : ℕ → ℝ)
  let P := (Y.map (fun a => x*a)).map (fun a => a + -((l : ℝ)*x))
  refine ⟨P.toProbabilityMeasure, ?_, ?_⟩
  · intro u
    rw [Measure.coe_toProbabilityMeasure]
    unfold P Y
    rw [charFun_map_add_const, charFun_map_mul, charFun_map_cast_poissonMeasure,
      ← Complex.exp_add, Real.inner_apply]
    have hl' : (l : ℂ) * (jumpEnergy x : ℂ) = m := by exact_mod_cast hl
    rw [← hl', mul_assoc, kernel_finite]
    unfold raw
    push_cast
    ring_nf
  have he : mgf id P t = Real.exp (l * (Real.exp (t*x) - 1 - t*x)) := by
    unfold P Y
    rw [mgf, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp only [id_eq, mul_add, ← mul_assoc, Real.exp_add]
    rw [integral_mul_const, poisson_real_mgf, ← Real.exp_add]
    congr 1
    ring
  rw [Measure.coe_toProbabilityMeasure, he]
  refine ⟨Real.exp_pos _,Real.exp_le_exp.mpr ?_⟩
  exact (mul_le_mul_of_nonneg_left (control_exp hM hx t) (by positivity : (0:ℝ) ≤ l)).trans_eq
    (by rw [mul_left_comm,hl])

private theorem finite_control {M : ℝ} (hM : 0 ≤ M) (S : Finset ℝ)
    (hS : ∀ x ∈ S, |x| ≤ M) (m : ℝ → ℝ≥0) (t : ℝ) :
    ∃ P : ProbabilityMeasure ℝ, (∀ u : ℝ, charFun (P : Measure ℝ) u =
      Complex.exp (∑ x ∈ S, (m x : ℂ) * exponentKernel u (coord x))) ∧
      0 < mgf id (P : Measure ℝ) t ∧ mgf id (P : Measure ℝ) t ≤
        Real.exp (control M t * ∑ x ∈ S, (m x : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨(Measure.dirac (0:ℝ)).toProbabilityMeasure, by simp [charFun_dirac], by simp [mgf]⟩
  | insert x S hx ih =>
    obtain ⟨P,hP,hp,hp'⟩ := ih (fun _ h => hS _ (mem_insert_of_mem h))
    obtain ⟨Q,hQ,hq,hq'⟩ := one_control hM (hS x (mem_insert_self ..)) (m x) t
    refine ⟨addLaw Q P, ?_, ?_⟩
    · intro u
      rw [addLaw_characteristic, hQ, hP, ← Complex.exp_add, sum_insert hx]
    rw [real_mgf_sum, sum_insert hx, mul_add, Real.exp_add]
    exact ⟨mul_pos hq hp, mul_le_mul hq' hp' hp.le (Real.exp_pos _).le⟩

private theorem approx_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (η : EnergyMeasure) (f : SimpleFunc Coord ℝ) (g : ℝ → G) :
    ∫ y, g (f y) ∂(η : Measure Coord) =
      ∑ z ∈ f.range, (η (f ⁻¹' {z}) : ℝ) • g z := by
  classical
  let w := fun z => (f ⁻¹' {z}).indicator (fun _ => g z)
  have hmeas (z : ℝ) : MeasurableSet (f ⁻¹' {z}) := f.measurable (measurableSet_singleton z)
  have heq (y : Coord) : g (f y) = ∑ z ∈ f.range, w z y := by
    rw [sum_eq_single_of_mem (f y) (f.mem_range_self y)]
    · simp [w]
    · intro z _ hne
      simp [w, Ne.symm hne]
  have hwi (z : ℝ) : Integrable (w z) (η : Measure Coord) :=
    (integrable_const _).indicator (hmeas z)
  simp_rw [heq]
  rw [integral_finsetSum _ (fun z _ => hwi z)]
  refine sum_congr rfl ?_
  intro z _
  rw [show w z = _ from rfl, integral_indicator_const _ (hmeas z), Measure.real,
    ← η.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]


set_option maxHeartbeats 600000 in
theorem exponential_of_bounded {η : EnergyMeasure} {M : ℝ} (hM : 0 ≤ M)
    (hη : BoundedJumps η M) {P : ProbabilityMeasure ℝ} (hP : Law η 0 P) :
    Exponential P := by
  intro t
  let g := SimpleFunc.approxOn physical measurable_physical Set.univ 0 (Set.mem_univ _)
  let f := fun n => (g n).map (fun x => min M (max (-M) x))
  have hbound (n : ℕ) (x : ℝ) (hx : x ∈ (f n).range) : |x| ≤ M := by
    obtain ⟨y, rfl⟩ := SimpleFunc.mem_range.mp hx
    exact abs_le.mpr ⟨le_min (by linarith) (le_max_left ..), min_le_left ..⟩
  have hf : ∀ᵐ y ∂(η : Measure Coord), Tendsto (fun n => coord (f n y)) atTop (𝓝 y) := by
    filter_upwards [hη] with y hy
    have hg : Tendsto (fun n => g n y) atTop (𝓝 (physical y)) :=
      SimpleFunc.tendsto_approxOn measurable_physical (Set.mem_univ 0) (by simp : physical y ∈ closure Set.univ)
    have ht := (tendsto_const_nhds (x := M)).min ((tendsto_const_nhds (x := -M)).max hg)
    rw [max_eq_right (abs_le.mp hy.2).1, min_eq_right (abs_le.mp hy.2).2] at ht
    have hc : Continuous coord := by unfold coord; fun_prop (disch := intro; positivity)
    have hlim := (hc.tendsto _).comp ht
    rw [physical_coord hy.1] at hlim
    exact hlim
  choose Q hQ hpos hcost using fun n =>
    finite_control hM (f n).range (hbound n) (fun z => η (f n ⁻¹' {z})) t
  have hlim : Tendsto Q atTop (𝓝 P) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro u
    let K : C(Coord,ℂ) := ⟨exponentKernel u,kernel_continuous u⟩
    have hint : Tendsto (fun n => ∫ y, exponentKernel u (coord (f n y)) ∂(η : Measure Coord))
        atTop (𝓝 (logFourier η u)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖K‖) ?_
        (integrable_const _) (fun n => Eventually.of_forall fun y => K.norm_coe_le_norm _)
        (hf.mono fun y hy => ((kernel_continuous u).tendsto y).comp hy)
      intro n
      exact (((f n).map (fun x => exponentKernel u (coord x))).measurable).aestronglyMeasurable
    rw [hP u, characteristic]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, sub_self, mul_zero, add_zero]
    refine hint.cexp.congr ?_
    intro n
    rw [hQ n, approx_integral η (f n) (fun x => exponentKernel u (coord x))]
    simp only [Complex.real_smul]
  have hfatou := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (P : Measure ℝ)) (μs := fun n => (Q n : Measure ℝ))
    (f := fun x => Real.exp (t*x)) (by fun_prop) (fun x => (Real.exp_pos _).le)
    (fun _ h => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim h)
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr ?_⟩
  refine hfatou.trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := Real.exp (control M t * energy η))))
  refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
  have hi : Integrable (fun x => Real.exp (t*x)) (Q n : Measure ℝ) := mgf_pos_iff.mp (hpos n)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have htotal := approx_integral η (f n) (fun _ => (1:ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, ← energy_real] at htotal
  rw [htotal]
  exact ENNReal.ofReal_le_ofReal (hcost n)

end

end LargeKT.Canonical

