module

public import LargeKT.Selection

/-!
# Gaussian translation inequality

Compare the moment generating functions of one-dimensional projections to derive
the density of a translated finite-dimensional standard Gaussian. Comparing a set
with a half-space at the same threshold identifies the smallest translated
measure.
-/

@[expose] public section

open Filter Topology Finset MeasureTheory ProbabilityTheory

namespace LargeKT

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_projection (v : E) :
    (stdGaussian E).map (fun x => inner ℝ v x) = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
  change (stdGaussian E).map (innerSL ℝ v) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm]

private theorem gaussian_projection_mgf (v : E) (t : ℝ) :
    mgf (fun x => inner ℝ v x) (stdGaussian E) t = Real.exp (‖v‖ ^ 2 * t ^ 2 / 2) := by
  rw [← mgf_id_map (by fun_prop), gaussian_projection, mgf_id_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)]
  simp

private theorem exponential_integral (v : E) :
    ∫ x, Real.exp (inner ℝ v x) ∂stdGaussian E = Real.exp (‖v‖ ^ 2 / 2) := by
  simpa [mgf] using gaussian_projection_mgf v 1

/-- The density ratio after subtracting `u` from `x`. -/
def gaussianWeight (u x : E) := Real.exp (-inner ℝ u x - ‖u‖ ^ 2 / 2)

def gaussianTilt (u : E) : Measure E :=
  (stdGaussian E).withDensity (fun x => ENNReal.ofReal (gaussianWeight u x))

private theorem gaussianWeight_integrable (u : E) :
    Integrable (gaussianWeight u) (stdGaussian E) := by
  have h : 0 < mgf (fun x => inner ℝ u x) (stdGaussian E) (-1) := by
    rw [gaussian_projection_mgf]
    exact Real.exp_pos _
  unfold gaussianWeight
  simpa only [neg_one_mul, Real.exp_add, sub_eq_add_neg] using!
    (mgf_pos_iff.mp h).mul_const (Real.exp (-(‖u‖ ^ 2 / 2)))

private theorem gaussianTilt_integral (u : E) (f : E → ℝ) :
    ∫ x, f x ∂gaussianTilt u = ∫ x, gaussianWeight u x * f x ∂stdGaussian E := by
  unfold gaussianTilt gaussianWeight
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private theorem shifted_projection_mgf (u v : E) (t : ℝ) :
    mgf (fun x => inner ℝ v x) ((stdGaussian E).map (fun x => x - u)) t =
      Real.exp (‖v‖ ^ 2 * t ^ 2 / 2 - t * inner ℝ v u) := by
  rw [Real.exp_sub, ← gaussian_projection_mgf, mgf, mgf, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_sub_right, mul_sub, Real.exp_sub]
  exact integral_div _ _

private theorem tilted_projection_mgf (u v : E) (t : ℝ) :
    mgf (fun x => inner ℝ v x) (gaussianTilt u) t =
      Real.exp (‖v‖ ^ 2 * t ^ 2 / 2 - t * inner ℝ v u) := by
  rw [mgf, gaussianTilt_integral]
  have hw (x : E) : gaussianWeight u x * Real.exp (t * inner ℝ v x) =
      Real.exp (inner ℝ (t • v - u) x) * Real.exp (-(‖u‖ ^ 2 / 2)) := by
    rw [gaussianWeight, ← Real.exp_add, ← Real.exp_add, inner_sub_left, real_inner_smul_left]
    congr 1
    ring
  simp_rw [hw]
  rw [integral_mul_const, exponential_integral, ← Real.exp_add, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  congr 1
  ring


private theorem gaussianTilt_probability (u : E) : IsProbabilityMeasure (gaussianTilt u) := by
  have h : ∫ x, gaussianWeight u x ∂stdGaussian E = 1 := by
    have hm := tilted_projection_mgf u u 0
    rw [mgf, gaussianTilt_integral] at hm
    simpa using hm
  refine ⟨?_⟩
  rw [gaussianTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (gaussianWeight_integrable u)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), h, ENNReal.ofReal_one]

/-- The density formula for translations of a standard Gaussian. -/
theorem gaussian_map_sub (u : E) :
    (stdGaussian E).map (fun x => x - u) = gaussianTilt u := by
  let ν := (stdGaussian E).map (fun x => x - u)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hγ : IsProbabilityMeasure (gaussianTilt u) := gaussianTilt_probability u
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply Measure.ext_of_charFun
  ext1 v
  let X := fun x : E => inner ℝ v x
  have hmgf : mgf X ν = mgf X (gaussianTilt u) := by
    ext t
    exact (shifted_projection_mgf u v t).trans (tilted_projection_mgf u v t).symm
  have hint : integrableExpSet X ν = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    intro t
    apply mgf_pos_iff.mp
    exact (shifted_projection_mgf u v t).symm ▸ Real.exp_pos _
  have hcomplex := eqOn_complexMGF_of_mgf hmgf (show Complex.I ∈
    {z : ℂ | z.re ∈ interior (integrableExpSet X ν)} by simp [hint])
  rw [charFun_apply, charFun_apply]
  simpa only [complexMGF, X, mul_comm Complex.I, real_inner_comm v] using! hcomplex

theorem gaussian_translate_real (u : E) {A : Set E} (hA : MeasurableSet A) :
    (stdGaussian E).real {x | x - u ∈ A} = ∫ x, A.indicator (gaussianWeight u) x ∂stdGaussian E := by
  have he : (stdGaussian E).map (fun x => x - u) A = (stdGaussian E) {x | x - u ∈ A} :=
    Measure.map_apply (by fun_prop) hA
  rw [gaussian_map_sub] at he
  change (stdGaussian E).real _ = _
  rw [Measure.real, ← he, ← Measure.real, ← integral_indicator_one hA, gaussianTilt_integral]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases hx : x ∈ A <;> simp [hx])


private theorem compare_gaussian_translates (u : E) {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hmass : (stdGaussian E).real B ≤ (stdGaussian E).real A)
    (c : ℝ) (hc : 0 ≤ c) (hlevel : ∀ x, x ∈ B ↔ gaussianWeight u x ≤ c) :
    (stdGaussian E).real {x | x - u ∈ B} ≤ (stdGaussian E).real {x | x - u ∈ A} := by
  rw [gaussian_translate_real u hA, gaussian_translate_real u hB]
  have ha := (gaussianWeight_integrable u).indicator hA
  have hb := (gaussianWeight_integrable u).indicator hB
  have hca := (integrable_const (μ := stdGaussian E) c).indicator hA
  have hcb := (integrable_const (μ := stdGaussian E) c).indicator hB
  have h := integral_mono (hb.add hca) (ha.add hcb) (by
    intro x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B
    · simp [hx, hy]
    · simpa [hx, hy] using (le_of_not_ge (mt (hlevel x).mpr hy))
    · simpa [hx, hy] using (hlevel x).mp hy
    · simp [hx, hy])
  simp only [Pi.add_apply] at h
  rw [integral_add hb hca, integral_add ha hcb, integral_indicator_const _ hA,
    integral_indicator_const _ hB, smul_eq_mul, smul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_right hmass hc]

private theorem gaussian_halfspace {v : E} (hv : ‖v‖ = 1) (z : ℝ) :
    (stdGaussian E).real {x | inner ℝ v x ≤ z} = normalCDF z := by
  have h := congrArg (fun μ : Measure ℝ => μ (Set.Iic z)) (gaussian_projection v)
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hv] at h
  simp only [one_pow, Real.toNNReal_one] at h
  exact congrArg ENNReal.toReal h

/-- Gaussian translation inequality. Choose the half-space for the prescribed quantile with
boundary perpendicular to the translation direction. The density ratio is smaller inside
the half-space and larger outside. -/
theorem gaussian_translation : GaussianTranslation (stdGaussian E) normalCDF := by
  intro A u z hA hz
  by_cases hu : u = 0
  · simpa [hu] using hz
  have hp := norm_pos_iff.mpr hu
  let v := (-‖u‖⁻¹) • u
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hp,
      inv_mul_cancel₀ hp.ne']
  have hvu : inner ℝ v u = -‖u‖ := by
    unfold v
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  let B := {x : E | inner ℝ v x ≤ z}
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hmass : (stdGaussian E).real B ≤ (stdGaussian E).real A :=
    (gaussian_halfspace hv z).trans_le hz
  have htranslate : (stdGaussian E).real {x | x - u ∈ B} = normalCDF (z - ‖u‖) := by
    rw [← gaussian_halfspace hv]
    congr 1
    ext x
    simp only [B, Set.mem_ofPred_eq, inner_sub_right, hvu]
    constructor <;> intro hx <;> linarith
  rw [← htranslate]
  refine compare_gaussian_translates u hA hB hmass (Real.exp (‖u‖ * z - ‖u‖ ^ 2 / 2))
    (Real.exp_pos _).le ?_
  intro x
  have heq : -inner ℝ u x = ‖u‖ * inner ℝ v x := by
    unfold v
    rw [real_inner_smul_left]
    field_simp
  rw [gaussianWeight, Real.exp_le_exp, heq, sub_le_sub_iff_right, mul_le_mul_iff_right₀ hp]
  rfl


/-- Coupling formulation of the lifting step for actual rows. The colors may use separate
sample spaces. Only the row marginals enter the argument, so the rows need not be
independent. -/
theorem colored_matching_of_central_couplings {t a M : ℕ} {L₀ ε ρ : ℝ}
    {R : Fin t → Edge} {r : Fin t → ℕ}
    (heb : EhrhardBorell (Fin t) (stdGaussian E) normalCDF)
    (F : Fin t → Family) (hs : ∀ i, Shifted (F i)) (hc : EndpointCapacity a M L₀ R r)
    (G : ℕ → E →L[ℝ] ℝ) {h : E} (hh : ‖h‖ ≤ ρ) (henv : ∀ j ≤ M, 0 ≤ G j h)
    (hε : 0 < ε) (w : Fin t → ℝ) (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2 * w i ≤ ∑ j, w j)
    {Ω : Fin t → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, Ω i → Edge) (Y : ∀ i, Ω i → E)
    (hunif : ∀ i, ∀ D ⊆ (Ico a (a + M)).powersetCard (r i),
      (P i).real {ω | X i ω ∈ D} = (#D : ℝ) / M.choose (r i))
    (hY : ∀ i, Measurable (Y i)) (hlaw : ∀ i, (P i).map (Y i) = stdGaussian E)
    (hbad : ∀ i, (P i).real {ω | ¬bridgeAccuracy (X i ω) (Y i ω) a M (r i) (w i) L₀ G h} ≤ ε)
    (hden : ∀ i, 2 * ε < centralDensity (F i) (R i) a M (r i))
    (hstrict : (t : ℝ) * ρ < ∑ i, w i *
      normalQuantile (centralDensity (F i) (R i) a M (r i) - 2 * ε)) :
    ∃ B : Fin t → Edge, (∀ i, B i ∈ F i) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) :=
  colored_matching_of_central_bands heb gaussian_translation F hs hc G hh hε w hw hbal
    (fun i => centralBand_of_coupling (P i) (X i) (Y i) (F i) (R i) (r i) G h
      hc.error_nonneg henv (hunif i) (hY i) (hlaw i) (hbad i)) hden hstrict

/-- For repeated rows of one shifted family, the Gaussian translation theorem supplies the
translation cost. -/
theorem matching_of_ehrhard_borell_and_bands {t a M : ℕ} {L₀ ε ρ : ℝ}
    {R : Fin t → Edge} {r : Fin t → ℕ}
    (heb : EhrhardBorell (Fin t) (stdGaussian E) normalCDF)
    {F : Family} (hs : Shifted F) (hc : EndpointCapacity a M L₀ R r)
    (G : ℕ → E →L[ℝ] ℝ) {h : E} (hh : ‖h‖ ≤ ρ) (hε : 0 < ε)
    (w : Fin t → ℝ) (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2 * w i ≤ ∑ j, w j)
    (hprob : ∀ i, centralDensity F (R i) a M (r i) - ε ≤
      (stdGaussian E).real (centralBand F (R i) a M (r i) (w i) L₀ G h))
    (hden : ∀ i, 2 * ε < centralDensity F (R i) a M (r i))
    (hstrict : (t : ℝ) * ρ < ∑ i, w i *
      normalQuantile (centralDensity F (R i) a M (r i) - 2 * ε)) :
    HasMatching F t :=
  matching_of_central_bands heb gaussian_translation hs hc G hh hε w hw hbal hprob hden hstrict

end

end LargeKT

