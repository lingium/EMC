module

public import LargeKT.HeatProduct

/-! Approximation of Gaussian sets by continuous functions with a common
constant value off a bounded neighborhood. -/

@[expose] public section

open Finset Filter Topology Set MeasureTheory ProbabilityTheory

namespace LargeKT.Heat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type} [Fintype ι] [Nonempty ι] {w z : ι → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem compact_separation (hw : ∀ i, 0 < w i) (K : ι → Set E)
    (hk : ∀ i, IsCompact (K i))
    (h : ¬ ∃ x : ι → E, (∀ i, x i ∈ K i) ∧ ∑ i, w i • x i = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ι → E, ∑ i, w i • x i = 0 →
      ∃ i, x i ∉ Metric.thickening δ (K i) := by
  classical
  let S := fun x : ι → E => ∑ i, w i • x i
  have hc : IsCompact (S '' Set.univ.pi K) :=
    (isCompact_univ_pi hk).image (by unfold S; fun_prop)
  have hn : (0 : E) ∉ S '' Set.univ.pi K := by
    rintro ⟨x, hx, he⟩
    exact h ⟨x, fun i => hx i (Set.mem_univ _), he⟩
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hn)
  have hp : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
  let δ := r / (∑ i, w i)
  refine ⟨δ, div_pos hr hp, ?_⟩
  intro x hx
  by_contra! hnear
  choose y hy hxy using fun i => Metric.mem_thickening_iff.mp (hnear i)
  have hmem : S y ∈ S '' Set.univ.pi K := ⟨y, fun i _ => hy i, rfl⟩
  apply he _ hmem
  rw [Metric.mem_ball, dist_zero_right]
  have hsub : S y = ∑ i, w i • (y i - x i) := by simp [S, smul_sub, sum_sub_distrib, hx]
  rw [hsub]
  apply (norm_sum_le ..).trans_lt
  have h0 : ∑ i, w i * δ = r := by rw [← sum_mul, mul_div_cancel₀ _ hp.ne']
  apply lt_of_lt_of_eq _ h0
  refine sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw i).le, ← dist_eq_norm, dist_comm]
  exact mul_lt_mul_of_pos_left (hxy i) (hw i)

private theorem smooth_set {K : Set E} (hk : IsCompact K) {δ l b : ℝ}
    (hδ : 0 < δ) (hl : l ≤ b) :
    ∃ f : E → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (normalCDF l) (normalCDF b)) ∧
      (∀ x ∉ Metric.thickening δ K, f x = normalCDF l) ∧
      (stdGaussian E).real K * normalCDF b ≤ ∫ x, f x ∂stdGaussian E := by
  have hsub : K ⊆ Metric.thickening δ K :=
    fun x hx => Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa⟩
  obtain ⟨g, hg0, hg1, hgb⟩ := exists_continuous_zero_one_of_isClosed
    (Metric.isOpen_thickening (δ := δ) (E := K)).isClosed_compl hk.isClosed
    (Set.disjoint_left.mpr (fun _ hx hx' => hx (hsub hx')))
  let f := fun x => normalCDF l + (normalCDF b - normalCDF l) * g x
  have hle := normalCDF_strictMono.monotone hl
  have hf : Continuous f := by unfold f; fun_prop
  have hb (x) : f x ∈ Icc (normalCDF l) (normalCDF b) := by
    obtain ⟨h1, h2⟩ := hgb x
    unfold f
    constructor <;> nlinarith
  have hzero (x) (hx : x ∉ Metric.thickening δ K) : f x = normalCDF l := by
    simp [f, show g x = 0 from hg0 hx]
  refine ⟨f, hf, hb, hzero, ?_⟩
  rw [← smul_eq_mul, ← integral_indicator_const _ hk.measurableSet]
  apply integral_mono ((integrable_const _).indicator hk.measurableSet) (bounded_integrable hf hb _)
  intro x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    dsimp [f]
    rw [show g x = 1 from hg1 hx]
    linarith
  · rw [Set.indicator_of_notMem hx]
    exact (cdf_range _).1.le.trans (hb x).1

theorem compact_selection (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2*w i ≤ ∑ j, w j)
    {K : ι → Set E} (hk : ∀ i, IsCompact (K i))
    (hz : ∀ i, normalCDF (z i) < (stdGaussian E).real (K i))
    (hpos : 0 < ∑ i, w i * z i) :
    ∃ x : ι → E, (∀ i, x i ∈ K i) ∧ ∑ i, w i • x i = 0 := by
  classical
  by_contra hno
  obtain ⟨δ, hδ, hsep⟩ := compact_separation hw K hk hno
  have ht : Tendsto normalCDF atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_Iic_atTop (gaussianReal 0 1))
    simpa only [measure_univ, ENNReal.toReal_one] using! h
  have hb : ∀ᶠ b in atTop, ∀ i, normalCDF (z i) < (stdGaussian E).real (K i) * normalCDF b := by
    apply eventually_all.mpr
    intro i
    have h := ht.const_mul ((stdGaussian E).real (K i))
    rw [mul_one] at h
    exact h.eventually_const_lt (hz i)
  obtain ⟨b, hb⟩ := hb.exists
  have htail : ∀ᶠ l in atBot, TailCondition w l b := by
    unfold TailCondition
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_le_atBot (b - 1 - ((∑ j, w j) * b) / w i)] with l hl
    have h : (∑ j, w j) * b / w i ≤ b - 1 - l := by linarith
    have he := (div_le_iff₀ (hw i)).mp h
    linarith
  obtain ⟨l, hl, htail⟩ := ((eventually_le_atBot b).and htail).exists
  choose f hf hbound hout hint using fun i => smooth_set (hk i) hδ hl
  have hR : ∀ᶠ R in atTop, ∀ i x, R ≤ ‖x‖ → f i x = normalCDF l := by
    apply eventually_all.mpr
    intro i
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
      ((hk i).isBounded.thickening (δ := δ))
    filter_upwards [eventually_gt_atTop M] with R hR
    intro x hx
    apply hout i x
    intro hx'
    have h' := Metric.mem_closedBall.mp (hM hx')
    rw [dist_zero_right] at h'
    linarith
  obtain ⟨R, hr, hR⟩ := ((eventually_ge_atTop 0).and hR).exists
  have h0 (x : ι → E) (hx : ∑ i, w i • x i = 0) :
      ∑ i, w i * normalQuantile (f i (x i)) ≤ 0 := by
    obtain ⟨j, hj⟩ := hsep x hx
    refine weighted_upper hw htail (fun i => ?_) (i := j) ?_
    · have h := hbound i (x i)
      exact (quantile_mono ⟨(cdf_range l).1.trans_le h.1, h.2.trans_lt (cdf_range b).2⟩
        (cdf_range b) h.2).trans_eq (quantile_cdf b)
    · rw [hout j _ hj, quantile_cdf]
      linarith
  apply hpos.not_ge
  apply le_trans _ (gaussian_functional hw hbal htail f hr hf hbound hR h0)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  let p := ∫ x, f i x ∂stdGaussian E
  have hlt : normalCDF (z i) < p := (hb i).trans_le (hint i)
  have hhi : p < 1 := by
    have h : p ≤ ∫ _x : E, normalCDF b ∂stdGaussian E :=
      integral_mono (bounded_integrable (hf i) (hbound i) _) (integrable_const _) (fun x => (hbound i x).2)
    exact (by simpa using h : p ≤ normalCDF b).trans_lt (cdf_range b).2
  apply normalCDF_strictMono.le_iff_le.mp
  exact hlt.le.trans_eq (normalCDF_quantile ((cdf_range _).1.trans hlt) hhi).symm

/-- Strict Gaussian zero-sum selection for arbitrary Borel sets. -/
theorem zero_selection (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2*w i ≤ ∑ j, w j)
    {A : ι → Set E} (hA : ∀ i, MeasurableSet (A i))
    (hz : ∀ i, normalCDF (z i) ≤ (stdGaussian E).real (A i))
    (hpos : 0 < ∑ i, w i * z i) :
    ∃ x : ι → E, (∀ i, x i ∈ A i) ∧ ∑ i, w i • x i = 0 := by
  classical
  have hp : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
  let ε := (∑ i, w i * z i) / (∑ i, w i) / 2
  have he : 0 < ε := half_pos (div_pos hpos hp)
  let z' := fun i => z i - ε
  have hsum : 0 < ∑ i, w i * z' i := by
    simp only [z', mul_sub, sum_sub_distrib, ← sum_mul, ε]
    rw [← mul_div_assoc, mul_div_cancel₀ _ hp.ne']
    linarith
  have hex (i) : ∃ K ⊆ A i, IsCompact K ∧ normalCDF (z' i) < (stdGaussian E).real K := by
    have hlt := (normalCDF_strictMono (show z' i < z i from sub_lt_self _ he)).trans_le (hz i)
    have hr := (ENNReal.ofReal_lt_iff_lt_toReal (cdf_range (z' i)).1.le
      (measure_ne_top (stdGaussian E) (A i))).mpr hlt
    obtain ⟨K, hsub, hc, hK⟩ := (hA i).exists_lt_isCompact hr
    exact ⟨K, hsub, hc, (ENNReal.ofReal_lt_iff_lt_toReal (cdf_range (z' i)).1.le
      (measure_ne_top (stdGaussian E) K)).mp hK⟩
  choose K hsub hc hK using hex
  obtain ⟨x, hx, hs⟩ := compact_selection hw hbal hc hK hsum
  exact ⟨x, fun i => hsub i (hx i), hs⟩

end LargeKT.Heat
