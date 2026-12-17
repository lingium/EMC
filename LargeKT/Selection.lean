module

public import Common.Prefix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Weighted zero-sum selection and lifting of central rows

Represent a lower bound on a Gaussian quantile by a real threshold `z` satisfying
`Φ z ≤ γ(A)`. This includes fibers of measure one without defining the inverse
distribution function at an endpoint.
-/

@[expose] public section

open Filter Topology Finset MeasureTheory ProbabilityTheory

namespace LargeKT

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*}

/-- A finite weighted sumset. The membership constraints apply only to coordinates in `I`. -/
def weightedSetSum (I : Finset ι) (w : ι → ℝ) (A : ι → Set V) : Set V :=
  {x | ∃ y : ι → V, (∀ i ∈ I, y i ∈ A i) ∧ (∑ i ∈ I, w i • y i) = x}

/-- Threshold formulation of the Ehrhard–Borell inequality for several sets. The sumset uses
outer measure. A lower bound on inner measure for measurable inputs suffices for this
formulation. -/
def EhrhardBorell (ι : Type*) (γ : Measure V) (Φ : ℝ → ℝ) : Prop :=
  ∀ (I : Finset ι) (w z : ι → ℝ) (A : ι → Set V),
    (∀ i ∈ I, 0 < w i) → 1 ≤ ∑ i ∈ I, w i →
    (∀ i ∈ I, 2 * w i ≤ 1 + ∑ j ∈ I, w j) →
    (∀ i ∈ I, MeasurableSet (A i)) → (∀ i ∈ I, Φ (z i) ≤ γ.real (A i)) →
    Φ (∑ i ∈ I, w i * z i) ≤ γ.real (weightedSetSum I w A)

/-- Translation by `u` costs at most `‖u‖` in the quantile. -/
def GaussianTranslation (γ : Measure V) (Φ : ℝ → ℝ) : Prop :=
  ∀ (A : Set V) (u : V) (z : ℝ), MeasurableSet A → Φ z ≤ γ.real A →
    Φ (z - ‖u‖) ≤ γ.real {x | x - u ∈ A}

variable [Fintype ι] {γ : Measure V} [IsProbabilityMeasure γ] {Φ : ℝ → ℝ}

/-- The inequality for several sets and symmetry give strict weighted zero-sum selection. -/
theorem weighted_zero_of_ehrhard_borell (heb : EhrhardBorell ι γ Φ)
    (hneg : γ.map (fun x => -x) = γ) (hmono : StrictMono Φ)
    (hsym : ∀ z, Φ (-z) = 1 - Φ z) (A : ι → Set V) (w z : ι → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hz : ∀ i, Φ (z i) ≤ γ.real (A i))
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2 * w i ≤ ∑ j, w j)
    (hstrict : 0 < ∑ i, w i * z i) :
    ∃ y : ι → V, (∀ i, y i ∈ A i) ∧ (∑ i, w i • y i) = 0 := by
  classical
  have hne : Nonempty ι := by
    by_contra! h
    simp at hstrict
  let m := Classical.choice hne
  let I := univ.erase m
  let a := fun i => w i / w m
  have hsum : (∑ i ∈ I, a i) = ((∑ i, w i) - w m) / w m := by
    unfold I a
    rw [← Finset.sum_div, sum_erase_eq_sub (mem_univ _)]
  have hsum1 : 1 ≤ ∑ i ∈ I, a i := by
    rw [hsum, le_div_iff₀ (hw m)]
    linarith [hbal m]
  have hbal' (i : ι) (_ : i ∈ I) : 2 * a i ≤ 1 + ∑ j ∈ I, a j := by
    rw [hsum]
    unfold a
    field_simp [hw m]
    rw [mul_add, mul_div_cancel₀ _ (hw m).ne']
    linarith [hbal i]
  have hmass := heb I a z A (fun i _ => div_pos (hw i) (hw m)) hsum1 hbal'
    (fun i _ => hA i) (fun i _ => hz i)
  have hscore : -z m < ∑ i ∈ I, a i * z i := by
    unfold a I
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, sum_erase_eq_sub (mem_univ _)]
    rw [← sub_div, lt_div_iff₀ (hw m)]
    linarith
  let R := (fun x : V => -x) ⁻¹' A m
  have hRm : MeasurableSet R := (hA m).preimage (by fun_prop)
  have hR : γ.real R = γ.real (A m) := by
    have heq : γ.map (fun x : V => -x) (A m) = γ R :=
      Measure.map_apply (by fun_prop) (hA m)
    rw [hneg] at heq
    simp only [Measure.real, heq]
  have hinter : ∃ v ∈ weightedSetSum I a A, v ∈ R := by
    by_contra! h
    have hsub : weightedSetSum I a A ⊆ Rᶜ := fun _ hv => h _ hv
    have hlt := (hmono hscore).trans_le (hmass.trans (measureReal_mono hsub))
    rw [hsym, measureReal_compl hRm, hR, probReal_univ] at hlt
    linarith [hz m]
  obtain ⟨v, ⟨y, hy, he⟩, hv⟩ := hinter
  let y' := Function.update y m (-v)
  have hy' (i : ι) (hi : i ∈ I) : y' i = y i :=
    Function.update_of_ne (mem_erase.mp hi).1 _ _
  refine ⟨y', ?_, ?_⟩
  · intro i
    by_cases hi : i = m
    · subst i
      rw [show y' m = -v from Function.update_self ..]
      exact hv
    · have hi' := mem_erase.mpr ⟨hi, mem_univ i⟩
      rw [hy' i hi']
      exact hy i hi'
  · have heq : ∑ i ∈ I, w i • y' i = w m • v := by
      rw [← he, smul_sum]
      refine sum_congr rfl ?_
      intro i hi
      rw [hy' i hi, smul_smul, show w m * a i = w i from mul_div_cancel₀ _ (hw m).ne']
    rw [← sum_erase_add univ _ (mem_univ m), heq, show y' m = -v from Function.update_self ..]
    simp


/-- Translate each row by `wᵢ⁻¹ • h`. After accounting for the translation cost, the
weighted sum of the selected vectors exactly cancels `#ι` copies of the common envelope. -/
theorem translated_zero_of_ehrhard_borell (heb : EhrhardBorell ι γ Φ)
    (hshift : GaussianTranslation γ Φ)
    (hneg : γ.map (fun x => -x) = γ) (hmono : StrictMono Φ)
    (hsym : ∀ z, Φ (-z) = 1 - Φ z) (A : ι → Set V) (w z : ι → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hz : ∀ i, Φ (z i) ≤ γ.real (A i))
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2 * w i ≤ ∑ j, w j)
    {h : V} {ρ : ℝ} (hh : ‖h‖ ≤ ρ)
    (hstrict : (Fintype.card ι : ℝ) * ρ < ∑ i, w i * z i) :
    ∃ y : ι → V, (∀ i, y i ∈ A i) ∧ (∑ i, (w i • y i + h)) = 0 := by
  let u := fun i => (w i)⁻¹ • h
  let B := fun i => {x | x - u i ∈ A i}
  let z' := fun i => z i - ‖u i‖
  have hB (i : ι) : MeasurableSet (B i) :=
    (hA i).preimage (show Measurable (fun x => x - u i) by fun_prop)
  have hz' (i : ι) : Φ (z' i) ≤ γ.real (B i) := hshift (A i) (u i) (z i) (hA i) (hz i)
  have hu (i : ι) : w i • u i = h := smul_inv_smul₀ (hw i).ne' h
  have hcost (i : ι) : w i * ‖u i‖ = ‖h‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (hw i)] using congrArg norm (hu i)
  have hstrict' : 0 < ∑ i, w i * z' i := by
    simp only [z', mul_sub, sum_sub_distrib, hcost, sum_const, card_univ, nsmul_eq_mul]
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_lt hstrict)
  obtain ⟨y, hy, he⟩ := weighted_zero_of_ehrhard_borell heb hneg hmono hsym B w z' hB hz'
    hw hbal hstrict'
  refine ⟨fun i => y i - u i, hy, ?_⟩
  simp only [smul_sub, hu, sub_add_cancel, he]


/-- The standard normal distribution function and its inverse on the open interval `(0, 1)`. -/
def normalCDF (a : ℝ) := (gaussianReal 0 1).real (Set.Iic a)

def normalQuantile := Function.invFun normalCDF

theorem normalCDF_strictMono : StrictMono normalCDF := by
  intro a b hab
  unfold normalCDF
  rw [← sub_pos, ← measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
  have heq : Set.Iic b \ Set.Iic a = Set.Ioc a b := by ext; simp [and_comm]
  rw [heq]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hzero
  have h := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hzero
  rw [Real.volume_Ioc] at h
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h

theorem normalCDF_neg (a : ℝ) : normalCDF (-a) = 1 - normalCDF a := by
  let μ := gaussianReal 0 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hneg : μ.map (fun x => -x) = μ := by simp [μ, gaussianReal_map_neg]
  have heq : μ (Set.Iic (-a)) = μ (Set.Ici a) := by
    calc
      _ = μ.map (fun x => -x) (Set.Iic (-a)) := by rw [hneg]
      _ = _ := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
        congr 1
        ext
        simp
  change μ.real (Set.Iic (-a)) = 1 - μ.real (Set.Iic a)
  have heq' : μ.real (Set.Iic (-a)) = μ.real (Set.Ici a) := by simp [Measure.real, heq]
  rw [heq', ← measureReal_congr Ioi_ae_eq_Ici, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ]

theorem normalCDF_continuous : Continuous normalCDF := by
  let μ := gaussianReal 0 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  let f := fun a : ℝ => (Set.Iic a).indicator (1 : ℝ → ℝ)
  refine continuous_iff_continuousAt.2 ?_
  intro a
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun y => f y x) (𝓝 a) (𝓝 (f a x)) := by
    have hne : ∀ᵐ x ∂μ, x ∉ ({a} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    filter_upwards [hne] with x hx
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne (show x ≠ a from hx) with h | h
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [f, h.le, (show x < y from hy).le]
    · filter_upwards [gt_mem_nhds h] with y hy
      simp [f, not_le.mpr h, not_le.mpr (show y < x from hy)]
  have hF (y : ℝ) : AEStronglyMeasurable (f y) μ :=
    (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable
  have hb (y x : ℝ) : ‖f y x‖ ≤ 1 := by
    unfold f
    simp only [Set.indicator]
    split <;> simp
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall hF) (Eventually.of_forall fun y => Eventually.of_forall (hb y))
    (integrable_const _) hlim
  simpa only [f, integral_indicator_one measurableSet_Iic] using! h

theorem normalCDF_quantile {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    normalCDF (normalQuantile p) = p := by
  have htop : Tendsto normalCDF atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_Iic_atTop (gaussianReal 0 1))
    simpa only [measure_univ, ENNReal.toReal_one] using! h
  obtain ⟨a, ha, h1, h2⟩ := ((eventually_ge_atTop 0).and
    ((htop.eventually_const_lt hp').and (htop.eventually_const_lt
      (show 1 - p < 1 by linarith)))).exists
  have hlo : normalCDF (-a) ≤ p := by rw [normalCDF_neg]; linarith
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (show -a ≤ a by linarith) normalCDF_continuous.continuousOn
    (show p ∈ Set.Icc _ _ from ⟨hlo, h1.le⟩)
  exact Function.invFun_eq ⟨z, hz⟩

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_symmetric : (stdGaussian E).map (fun x => -x) = stdGaussian E :=
  stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))

/-- Weighted zero-sum selection as stated in the paper. The only additional inequality
assumed is Ehrhard–Borell for several sets. -/
theorem gaussian_zero_selection (heb : EhrhardBorell ι (stdGaussian E) normalCDF)
    (A : ι → Set E) (w : ι → ℝ)
    (hA : ∀ i, MeasurableSet (A i))
    (hp : ∀ i, (stdGaussian E).real (A i) ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2 * w i ≤ ∑ j, w j)
    (hstrict : 0 < ∑ i, w i * normalQuantile ((stdGaussian E).real (A i))) :
    ∃ y : ι → E, (∀ i, y i ∈ A i) ∧ (∑ i, w i • y i) = 0 :=
  weighted_zero_of_ehrhard_borell heb gaussian_symmetric normalCDF_strictMono normalCDF_neg
    A w _ hA (fun i => (normalCDF_quantile (hp i).1 (hp i).2).le) hw hbal hstrict

end Gaussian


section Central

variable {a M k n t : ℕ}

/-- The central interval is the zero-based `Ico a (a+M)`. With the endpoints fixed, keep the
central portions of all actual edges. -/
def centralFiber (F : Family) (R : Edge) (a M r : ℕ) : Family :=
  ((Ico a (a + M)).powersetCard r).filter fun A => A ∪ R ∈ F

def centralDensity (F : Family) (R : Edge) (a M r : ℕ) :=
  ((centralFiber F R a M r).card : ℝ) / M.choose r

/-- Interpret the linear function `G j` on the common whitened space as bridge coordinate
`j`. Each point needs an actual row satisfying all central prefix bounds simultaneously. -/
def centralBand (F : Family) (R : Edge) (a M r : ℕ) (w L₀ : ℝ)
    (G : ℕ → V →L[ℝ] ℝ) (h : V) : Set V :=
  {g | ∃ A ∈ centralFiber F R a M r, ∀ j ≤ M,
    ((A ∩ range (a + j)).card : ℝ) ≤ (j : ℝ) / M * r + G j (w • g + h) + 20 * L₀}

omit [MeasurableSpace V] [BorelSpace V] in
theorem centralBand_closed (F : Family) (R : Edge) (a M r : ℕ) (w L₀ : ℝ)
    (G : ℕ → V →L[ℝ] ℝ) (h : V) : IsClosed (centralBand F R a M r w L₀ G h) := by
  let D := fun A : Edge => fun j : ℕ => {g : V |
    ((A ∩ range (a + j)).card : ℝ) ≤ (j : ℝ) / M * r + G j (w • g + h) + 20 * L₀}
  have heq : centralBand F R a M r w L₀ G h =
      ⋃ A ∈ centralFiber F R a M r, ⋂ j, ⋂ _ : j ≤ M, D A j := by
    ext
    simp [centralBand, D]
  rw [heq]
  refine isClosed_biUnion_finset (fun A _ => isClosed_iInter (fun j => isClosed_iInter (fun _ => ?_)))
  exact isClosed_le continuous_const (by fun_prop)

/-- The common translation envelope bounds the interior errors. The boundary errors are at
most `20L₀`. -/
def bridgeAccuracy (A : Edge) (g : V) (a M r : ℕ) (w L₀ : ℝ)
    (G : ℕ → V →L[ℝ] ℝ) (h : V) : Prop :=
  ∀ j ≤ M, |((A ∩ range (a + j)).card : ℝ) - (j : ℝ) / M * r - w * G j g| ≤
    if L₀ ≤ (r : ℝ) / M * ↑(min j (M - j)) then G j h else 20 * L₀

omit [IsProbabilityMeasure γ] in
/-- Any coupling with the specified marginals and error probability bound yields a lower
bound on the measure of the actual fiber band. -/
theorem centralBand_of_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Edge) (Y : Ω → V)
    (F : Family) (R : Edge) (r : ℕ) {w L₀ ε : ℝ} (G : ℕ → V →L[ℝ] ℝ) (h : V)
    (hL : 0 ≤ L₀) (henv : ∀ j ≤ M, 0 ≤ G j h)
    (hunif : ∀ D ⊆ (Ico a (a + M)).powersetCard r,
      P.real {ω | X ω ∈ D} = (#D : ℝ) / M.choose r)
    (hY : Measurable Y) (hlaw : P.map Y = γ)
    (hbad : P.real {ω | ¬bridgeAccuracy (X ω) (Y ω) a M r w L₀ G h} ≤ ε) :
    centralDensity F R a M r - ε ≤ γ.real (centralBand F R a M r w L₀ G h) := by
  let B := centralBand F R a M r w L₀ G h
  let bad := {ω | ¬bridgeAccuracy (X ω) (Y ω) a M r w L₀ G h}
  have hsub : {ω | X ω ∈ centralFiber F R a M r} ⊆ (Y ⁻¹' B) ∪ bad := by
    intro ω hω
    by_cases hgood : bridgeAccuracy (X ω) (Y ω) a M r w L₀ G h
    · refine Or.inl ⟨X ω, hω, fun j hj => ?_⟩
      have he := (le_abs_self _).trans (hgood j hj)
      rw [map_add, map_smul, smul_eq_mul]
      split at he <;> linarith [henv j hj]
    · exact Or.inr hgood
  have hB : P.real (Y ⁻¹' B) = γ.real B := by
    unfold Measure.real
    rw [← hlaw, Measure.map_apply hY (centralBand_closed ..).measurableSet]
  have hc := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  rw [hB, hunif (centralFiber F R a M r) (filter_subset _ _)] at hc
  change P.real bad ≤ ε at hbad
  change centralDensity F R a M r ≤ γ.real B + P.real bad at hc
  exact sub_le_iff_le_add.mpr (hc.trans (add_le_add_right hbad _))


/-- Prefix capacities for the fixed endpoints. Reserve slack at just two cuts and use
integer counts for the remaining external prefixes. -/
structure EndpointCapacity (a M : ℕ) (L₀ : ℝ) (R : Fin t → Edge) (r : Fin t → ℕ) : Prop where
  length_pos : 0 < M
  error_nonneg : 0 ≤ L₀
  outside : ∀ i, Disjoint (R i) (Ico a (a + M))
  before : ∀ x < a, ∑ i, #(R i ∩ range x) ≤ x
  after : ∀ x, a + M < x → ∑ i, (r i + #(R i ∩ range x)) ≤ x
  left : (∑ i, ((R i ∩ range a).card : ℝ)) + 100 * L₀ * t ≤ a
  right : (∑ i, ((R i ∩ range a).card : ℝ)) + (∑ i, (r i : ℝ)) + 100 * L₀ * t ≤
    (a : ℝ) + M

variable {L₀ : ℝ} {R : Fin t → Edge} {r : Fin t → ℕ}

theorem EndpointCapacity.interpolate (hc : EndpointCapacity a M L₀ R r) {j : ℕ} (hj : j ≤ M) :
    (∑ i, ((R i ∩ range a).card : ℝ)) + (j : ℝ) / M * (∑ i, (r i : ℝ)) + 20 * L₀ * t ≤
      (a : ℝ) + j := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr hc.length_pos
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / M := div_nonneg (Nat.cast_nonneg _) hM.le
  have hj1 : (j : ℝ) / M ≤ 1 := (div_le_one hM).mpr (Nat.cast_le.mpr hj)
  have hl := mul_le_mul_of_nonneg_left hc.left (sub_nonneg.mpr hj1)
  have hr := mul_le_mul_of_nonneg_left hc.right hj0
  have hx : (j : ℝ) / M * M = j := div_mul_cancel₀ _ hM.ne'
  linarith only [hl, hr, hx, mul_nonneg hc.error_nonneg (Nat.cast_nonneg t)]

theorem EndpointCapacity.central_root (hc : EndpointCapacity a M L₀ R r) {j : ℕ} (hj : j ≤ M)
    (i : Fin t) : R i ∩ range (a + j) = R i ∩ range a := by
  refine Subset.antisymm ?_ (inter_subset_inter_left (range_mono (Nat.le_add_right _ _)))
  intro v hv
  obtain ⟨hr, hv⟩ := mem_inter.mp hv
  refine mem_inter.mpr ⟨hr, mem_range.mpr ?_⟩
  by_contra! h
  exact disjoint_left.mp (hc.outside i) hr (mem_Ico.mpr ⟨h,
    (mem_range.mp hv).trans_le (Nat.add_le_add_left hj a)⟩)

omit [MeasurableSpace V] [BorelSpace V] in
/-- After cancellation of the weighted bridges, the actual rows satisfy every prefix
capacity, including those outside the central interval. -/
theorem capacity_of_synchronized_rows (hc : EndpointCapacity a M L₀ R r) (A : Fin t → Edge)
    (hA : ∀ i, A i ∈ (Ico a (a + M)).powersetCard (r i))
    (G : ℕ → V →L[ℝ] ℝ) (v : Fin t → V) (hv : ∑ i, v i = 0)
    (hband : ∀ i, ∀ j ≤ M, ((A i ∩ range (a + j)).card : ℝ) ≤
      (j : ℝ) / M * r i + G j (v i) + 20 * L₀) :
    ∀ x : ℕ, ∑ i, #((A i ∪ R i) ∩ range x) ≤ x := by
  intro x
  have hrow (i : Fin t) : #((A i ∪ R i) ∩ range x) ≤
      #(A i ∩ range x) + #(R i ∩ range x) := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  refine le_trans (sum_le_sum fun i _ => hrow i) ?_
  by_cases hl : x < a
  · refine le_trans (sum_le_sum ?_) (hc.before x hl)
    intro i _
    have hd : Disjoint (A i) (range x) := by
      refine disjoint_left.mpr ?_
      intro v hv hvx
      have hv' := (mem_Ico.mp ((mem_powersetCard.mp (hA i)).1 hv)).1
      exact (mem_range.mp hvx).not_ge (hl.le.trans hv')
    simp [disjoint_iff_inter_eq_empty.mp hd]
  by_cases hr : a + M < x
  · refine le_trans (sum_le_sum ?_) (hc.after x hr)
    intro i _
    exact Nat.add_le_add_right ((card_le_card inter_subset_left).trans_eq
      (mem_powersetCard.mp (hA i)).2) _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hl)
  have hj : j ≤ M := by omega
  have hG : ∑ i, G j (v i) = 0 := by rw [← map_sum, hv, map_zero]
  have hsum := sum_le_sum (s := univ) (fun i _ => hband i j hj)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hG, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcap : (∑ i, (((A i ∩ range (a + j)).card : ℝ) + ((R i ∩ range (a + j)).card : ℝ))) ≤
      (a : ℝ) + j := by
    simp only [hc.central_root hj, sum_add_distrib]
    linarith only [hsum, hc.interpolate hj]
  exact_mod_cast hcap


theorem centralDensity_le_one (F : Family) (R : Edge) (a M r : ℕ) :
    centralDensity F R a M r ≤ 1 := by
  unfold centralDensity
  by_cases hd : M.choose r = 0
  · simp [hd]
  rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)), Nat.cast_le]
  have hsub : centralFiber F R a M r ⊆ (Ico a (a + M)).powersetCard r := filter_subset _ _
  simpa [card_powersetCard, Nat.card_Ico] using card_le_card hsub

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A strict quantile reward and a lower bound for the measures of the actual fiber bands
give a matching with one row per color. The common linear bridge `G` may have singular
covariance. -/
theorem colored_matching_of_central_bands
    (heb : EhrhardBorell (Fin t) (stdGaussian E) normalCDF)
    (hshift : GaussianTranslation (stdGaussian E) normalCDF)
    (F : Fin t → Family) (hs : ∀ i, Shifted (F i)) (hc : EndpointCapacity a M L₀ R r)
    (G : ℕ → E →L[ℝ] ℝ) {h : E} {ρ ε : ℝ} (hh : ‖h‖ ≤ ρ) (hε : 0 < ε)
    (w : Fin t → ℝ) (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2 * w i ≤ ∑ j, w j)
    (hprob : ∀ i, centralDensity (F i) (R i) a M (r i) - ε ≤
      (stdGaussian E).real (centralBand (F i) (R i) a M (r i) (w i) L₀ G h))
    (hden : ∀ i, 2 * ε < centralDensity (F i) (R i) a M (r i))
    (hstrict : (t : ℝ) * ρ < ∑ i, w i *
      normalQuantile (centralDensity (F i) (R i) a M (r i) - 2 * ε)) :
    ∃ B : Fin t → Edge, (∀ i, B i ∈ F i) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) := by
  let A := fun i => centralBand (F i) (R i) a M (r i) (w i) L₀ G h
  let z := fun i => normalQuantile (centralDensity (F i) (R i) a M (r i) - 2 * ε)
  have hA (i : Fin t) : MeasurableSet (A i) := (centralBand_closed ..).measurableSet
  have hz (i : Fin t) : normalCDF (z i) ≤ (stdGaussian E).real (A i) := by
    have hhi : centralDensity (F i) (R i) a M (r i) - 2 * ε < 1 := by
      linarith [centralDensity_le_one (F i) (R i) a M (r i)]
    rw [show normalCDF (z i) = _ from normalCDF_quantile (sub_pos.mpr (hden i)) hhi]
    exact le_trans (by linarith) (hprob i)
  obtain ⟨y, hy, heq⟩ := translated_zero_of_ehrhard_borell heb hshift gaussian_symmetric
    normalCDF_strictMono normalCDF_neg A w z hA hz hw hbal hh (by simpa [z] using hstrict)
  unfold A centralBand at hy
  simp only [Set.mem_ofPred_eq] at hy
  choose X hX hbound using hy
  have hrank := fun i => (mem_filter.mp (hX i)).1
  have hcap := capacity_of_synchronized_rows hc X hrank G (fun i => w i • y i + h) heq hbound
  exact prefix_allocation_colored F hs (fun i => X i ∪ R i)
    (fun i => (mem_filter.mp (hX i)).2) hcap

/-- Lifting actual rows from one family. -/
theorem matching_of_central_bands
    (heb : EhrhardBorell (Fin t) (stdGaussian E) normalCDF)
    (hshift : GaussianTranslation (stdGaussian E) normalCDF)
    {F : Family} (hs : Shifted F) (hc : EndpointCapacity a M L₀ R r)
    (G : ℕ → E →L[ℝ] ℝ) {h : E} {ρ ε : ℝ} (hh : ‖h‖ ≤ ρ) (hε : 0 < ε)
    (w : Fin t → ℝ) (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2 * w i ≤ ∑ j, w j)
    (hprob : ∀ i, centralDensity F (R i) a M (r i) - ε ≤
      (stdGaussian E).real (centralBand F (R i) a M (r i) (w i) L₀ G h))
    (hden : ∀ i, 2 * ε < centralDensity F (R i) a M (r i))
    (hstrict : (t : ℝ) * ρ < ∑ i, w i *
      normalQuantile (centralDensity F (R i) a M (r i) - 2 * ε)) :
    HasMatching F t :=
  colored_matching_of_central_bands heb hshift (fun _ => F) (fun _ => hs) hc G hh hε w hw hbal
    hprob hden hstrict

end Central


private theorem prefix_split_card (A : Edge) {u v : ℕ} (huv : u ≤ v) :
    #(A ∩ range v) = #(A ∩ range u) + #(A ∩ Ico u v) := by
  have heq : range v = range u ∪ Ico u v := by
    ext i
    simp only [mem_range, mem_union, mem_Ico]
    omega
  rw [heq, inter_union_distrib_left, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hi hj =>
    (mem_range.mp (mem_inter.mp hi).2).not_ge (mem_Ico.mp (mem_inter.mp hj).2).1

/-- When every row places its vertices at the end of a block, it suffices to check the two
boundaries of that block. -/
theorem block_capacity_of_endpoints {u x v : ℕ} (hux : u ≤ x) (hxv : x ≤ v)
    (A : ι → Edge)
    (hmax : ∀ i, ∀ p ∈ A i, u ≤ p → ∀ q, p ≤ q → q < v → q ∈ A i)
    (hl : ∑ i, #(A i ∩ range u) ≤ u) (hr : ∑ i, #(A i ∩ range v) ≤ v) :
    ∑ i, #(A i ∩ range x) ≤ x := by
  by_cases huv : u = v
  · rwa [show x = v by omega]
  have hrow (i : ι) : (v - u) * #(A i ∩ range x) ≤
      (v - x) * #(A i ∩ range u) + (x - u) * #(A i ∩ range v) := by
    rw [show v - u = (v - x) + (x - u) by omega, Nat.add_mul]
    by_cases he : A i ∩ Ico u x = ∅
    · have heq : #(A i ∩ range x) = #(A i ∩ range u) := by
        rw [prefix_split_card _ hux, he, card_empty, Nat.add_zero]
      have hh := card_le_card (inter_subset_inter_left (s := A i) (range_mono hxv))
      exact Nat.add_le_add (Nat.mul_le_mul_left _ heq.le) (Nat.mul_le_mul_left _ hh)
    · obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr he
      obtain ⟨hpa, hp'⟩ := mem_inter.mp hp
      obtain ⟨hup, hpx⟩ := mem_Ico.mp hp'
      have hsub : Ico x v ⊆ A i := fun q hq =>
        hmax i p hpa hup q (hpx.le.trans (mem_Ico.mp hq).1) (mem_Ico.mp hq).2
      have hleft : #(A i ∩ range x) ≤ #(A i ∩ range u) + (x - u) := by
        rw [prefix_split_card _ hux]
        exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans_eq (Nat.card_Ico _ _)) _
      rw [prefix_split_card _ hxv, inter_eq_right.mpr hsub, Nat.card_Ico]
      linarith [Nat.mul_le_mul_left (v - x) hleft]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v - u by omega)
  rw [mul_sum]
  refine (sum_le_sum (s := univ) fun i _ => hrow i).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ hr)).trans ?_
  rw [show v - u = (v - x) + (x - u) by omega]
  conv_lhs => lhs; rhs; rw [show u = x - (x - u) by omega]
  rw [Nat.mul_sub, show v = x + (v - x) by omega]
  simp only [Nat.add_sub_cancel_left, Nat.add_mul, Nat.mul_add]
  have hle := Nat.mul_le_mul_left (v - x) (Nat.sub_le x u)
  rw [Nat.mul_comm (x - u) (v - x)]
  omega

end

end LargeKT

