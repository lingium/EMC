module

public import LargeKT.FirstVariation

/-! The supporting slope is attained almost everywhere on the actual jumps. -/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

def physical (y : Coord) := y.val / (1 - |y.val|)

theorem measurable_physical : Measurable physical := by unfold physical; fun_prop

theorem physical_coord {y : Coord} (hy : |y.val| < 1) : coord (physical y) = y := by
  have hp := sub_pos.mpr hy
  apply Subtype.ext
  change y.val / (1-|y.val|) / (1 + |y.val / (1-|y.val|)|) = y.val
  rw [abs_div, abs_of_pos hp]
  have he : 1 + |y.val| / (1-|y.val|) = 1/(1-|y.val|) := by field_simp; ring
  rw [he, div_div_div_cancel_right₀ hp.ne', div_one]

theorem physical_kernel (u : ℝ) (y : Coord) :
    (jumpEnergy (physical y) : ℂ) * exponentKernel u y = raw u (physical y) := by
  rcases (abs_le.mpr y.property).eq_or_lt with h | h
  · simp [physical,h,raw]
  · conv_lhs => rhs; rhs; rw [← physical_coord h]
    exact kernel_finite u _

theorem physical_lower {η : EnergyMeasure} (h : Supported η 1) :
    ∀ᵐ y ∂(η : Measure Coord), -1 ≤ physical y := by
  filter_upwards [h] with y hy
  rcases (abs_le.mpr y.property).eq_or_lt with he | he
  · simp [physical,he]
  · exact (le_div_iff₀ (sub_pos.mpr he)).mpr hy

theorem rate_mass (R : FiniteMeasure ℝ) :
    (R.mass : ℝ) = (R : Measure ℝ).real univ := by
  rw [Measure.real, ← R.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
  rfl

theorem measure_inequality {η S : EnergyMeasure} {c : ℝ≥0}
    (h : (S : Measure Coord) ≤ (c : ℝ≥0∞) • (η : Measure Coord)) : Removable η S := by
  refine ⟨c,fun A _ => ?_⟩
  rw [← ENNReal.coe_le_coe, S.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_mul,
    η.ennreal_coeFn_eq_coeFn_toMeasure]
  simpa only [smul_apply, smul_eq_mul] using h A

private theorem physical_packet (m : Minimizer) (N : ℕ) :
    let μ := (m.η : Measure Coord).restrict {y | |physical y| ≤ N}
    ∃ A : Packet, Removable m.η A.part ∧
      A.shift = (∫ y, physical y ∂μ) ∧ Packet.profit m.P A = ∫ y, gain m.P (physical y) ∂μ := by
  intro μ
  let g := fun y => jumpEnergy (physical y)
  have hg : Measurable g := by
    have h := measurable_physical
    unfold g jumpEnergy
    fun_prop
  have hset : MeasurableSet {y | |physical y| ≤ (N : ℝ)} :=
    measurableSet_le (continuous_abs.measurable.comp measurable_physical) measurable_const
  have hbound : ∀ᵐ y ∂μ, |physical y| ≤ N := ae_restrict_mem hset
  have h1 : Integrable physical μ := Integrable.of_bound measurable_physical.aestronglyMeasurable _
    (hbound.mono fun y hy => by rw [Real.norm_eq_abs]; exact hy)
  have hg' : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable (N : ℝ)
    (hbound.mono fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (jumpEnergy_nonneg _)]
      exact (min_le_right ..).trans hy)
  let S : EnergyMeasure := ⟨μ.withDensity (fun y => ENNReal.ofReal (g y)),
    isFiniteMeasure_withDensity_ofReal hg'.hasFiniteIntegral⟩
  let R : FiniteMeasure ℝ := ⟨μ.map physical, inferInstance⟩
  have hsupport : Supported S 1 := m.support.filter_mono
    ((withDensity_absolutelyContinuous μ _).ae_le.trans (ae_mono Measure.restrict_le_self))
  have hFourier (t : ℝ) : logFourier S t =
      charFun (R : Measure ℝ) t - (R.mass : ℂ) - (↑(∫ y, physical y ∂μ) : ℂ)*t*Complex.I := by
    have hh (y : Coord) : ENNReal.ofReal (g y) < ⊤ := ENNReal.ofReal_lt_top
    rw [logFourier, rate_mass, charFun_apply]
    dsimp only [S,R,FiniteMeasure.toMeasure_mk]
    rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal (Eventually.of_forall hh),
      integral_map measurable_physical.aemeasurable (by fun_prop), Measure.real,
      Measure.map_apply measurable_physical MeasurableSet.univ, Set.preimage_univ]
    simp only [g, ENNReal.toReal_ofReal (jumpEnergy_nonneg _), Complex.real_smul, physical_kernel, raw]
    have hw' : Integrable (fun y => Complex.exp ((physical y : ℂ)*t*Complex.I)) μ := by
      refine Integrable.of_bound (by have := measurable_physical; fun_prop) 1 ?_
      exact Eventually.of_forall fun y => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    have hd : Integrable (fun y => Complex.exp ((physical y : ℂ)*t*Complex.I) - 1) μ :=
      hw'.sub (integrable_const _)
    have hterm : Integrable (fun y => (physical y : ℂ) * t * Complex.I) μ :=
      (h1.ofReal.mul_const (t:ℂ)).mul_const _
    rw [integral_sub hd hterm, integral_sub hw' (integrable_const _), integral_const,
      integral_mul_const, integral_mul_const, integral_complex_ofReal, Complex.real_smul, mul_one]
    simp only [Real.inner_apply, Complex.ofReal_mul, Measure.real]
  let A : Packet := ⟨S,R, ∫ y, physical y ∂μ, hsupport,hFourier⟩
  refine ⟨A,?_,rfl,?_⟩
  · apply measure_inequality (c := N)
    have hle : (S : Measure Coord) ≤ (N : ℝ≥0∞) • μ := by
      rw [← withDensity_const]
      refine withDensity_mono ?_
      filter_upwards [hbound] with y hy
      have hh : g y ≤ (N:ℝ) := (min_le_right ..).trans hy
      simpa using ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.coe_natCast]
    exact hle.trans (by
      intro E
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_right (show μ E ≤ (m.η : Measure Coord) E from Measure.restrict_le_self _) _)
  · exact integral_map measurable_physical.aemeasurable (gain_measurable m.P).aestronglyMeasurable


def Supporting (m : Minimizer) (d : ℝ) : Prop :=
  0 < d ∧ (∀ A : Packet, Packet.profit m.P A ≤ d*A.shift) ∧
    ∀ A : Packet, Removable m.η A.part → Packet.profit m.P A = d*A.shift

theorem Supporting.upper {m : Minimizer} {d x : ℝ} (h : Supporting m d) (hx : -1 ≤ x) :
    gain m.P x ≤ d*x := by
  have hu := h.2.1 (Packet.point x hx)
  rw [Packet.profit_point] at hu
  exact hu

theorem Supporting.no_drift {m : Minimizer} {d : ℝ} (h : Supporting m d) :
    (m.η : Measure Coord) {infinity} = 0 := by
  by_contra hne
  have hp : 0 < m.η {infinity} :=
    pos_iff_ne_zero.mpr (mt ((m.η.null_iff_toMeasure_null _).mp) hne)
  have hr : Removable m.η Packet.drift.part := by
    refine ⟨(m.η {infinity})⁻¹, fun A hA => ?_⟩
    change (Measure.dirac infinity A).toNNReal ≤ _
    by_cases hm : infinity ∈ A
    · rw [Measure.dirac_apply_of_mem hm, ENNReal.toNNReal_one, inv_mul_eq_div,
        one_le_div hp]
      exact ENNReal.coe_le_coe.mp (by
        rw [m.η.ennreal_coeFn_eq_coeFn_toMeasure, m.η.ennreal_coeFn_eq_coeFn_toMeasure]
        exact measure_mono (singleton_subset_iff.mpr hm))
    · rw [Measure.dirac_apply' _ hA, indicator_of_notMem hm, ENNReal.toNNReal_zero]
      exact zero_le
  have he := h.2.2 Packet.drift hr
  rw [Packet.profit_drift, show Packet.drift.shift = 1 by rfl, mul_one] at he
  exact h.1.ne he

theorem Supporting.finite {m : Minimizer} {d : ℝ} (h : Supporting m d) :
    ∀ᵐ y ∂(m.η : Measure Coord), |y.val| < 1 := by
  filter_upwards [m.support, measure_eq_zero_iff_ae_notMem.mp h.no_drift] with y hy hy'
  have hmax : |y.val| ≤ 1 := abs_le.mpr y.property
  refine hmax.lt_of_ne ?_
  intro he
  rw [he] at hy
  have hp : 0 ≤ y.val := by linarith
  rw [abs_of_nonneg hp] at he
  exact hy' (show y = infinity from Subtype.ext he)

theorem Supporting.equality {m : Minimizer} {d : ℝ} (h : Supporting m d) :
    ∀ᵐ y ∂(m.η : Measure Coord), gain m.P (physical y) = d * physical y := by
  have ht (N : ℕ) : ∀ᵐ y ∂(m.η : Measure Coord),
      |physical y| ≤ N → gain m.P (physical y) = d * physical y := by
    let μ := (m.η : Measure Coord).restrict {y | |physical y| ≤ (N:ℝ)}
    have hset : MeasurableSet {y | |physical y| ≤ (N:ℝ)} :=
      measurableSet_le (continuous_abs.measurable.comp measurable_physical) measurable_const
    refine (ae_restrict_iff' hset).mp ?_
    obtain ⟨A,hA,hshift,hprofit⟩ := physical_packet m N
    have hval := h.2.2 A hA
    rw [hshift,hprofit] at hval
    have hx : Integrable physical μ :=
      Integrable.of_bound measurable_physical.aestronglyMeasurable N
        ((ae_restrict_mem hset).mono fun y hy => by rw [Real.norm_eq_abs]; exact hy)
    have hg : Integrable (fun y => gain m.P (physical y)) μ :=
      (gain_integrable m.P (μ.map physical)).comp_measurable measurable_physical
    have hnon : (0 : Coord → ℝ) ≤ᵐ[μ] fun y => d * physical y - gain m.P (physical y) :=
      ((physical_lower m.support).filter_mono (ae_mono Measure.restrict_le_self)).mono
        (fun _ hy => sub_nonneg.mpr (h.upper hy))
    have hi : Integrable (fun y => d * physical y - gain m.P (physical y)) μ :=
      (hx.const_mul d).sub hg
    have hzero : ∫ y, d * physical y - gain m.P (physical y) ∂μ = 0 := by
      rw [integral_sub (hx.const_mul d) hg, integral_const_mul]
      exact sub_eq_zero.mpr hval.symm
    exact ((integral_eq_zero_iff_of_nonneg_ae hnon hi).mp hzero).mono
      fun y hy => (sub_eq_zero.mp hy).symm
  filter_upwards [ae_all_iff.mpr ht] with y hy
  obtain ⟨N,hN⟩ := exists_nat_gt |physical y|
  exact hy N hN.le

/-- Positive scale and signed contact identities on the actual jump coordinates. -/
structure Contact (m : Minimizer) where
  ρ : ℝ
  pos : 0 < ρ
  price : Supporting m (ρ * failure m.P)

theorem contact_exists (m : Minimizer) : Nonempty (Contact m) := by
  obtain ⟨d,hd,hp,hq⟩ := contact_price m
  refine ⟨⟨d/failure m.P, div_pos hd m.lower, ?_⟩⟩
  rw [div_mul_cancel₀ _ m.lower.ne']
  exact ⟨hd,hp,hq⟩

namespace Contact

variable {m : Minimizer}

theorem actual (c : Contact m) : ∀ᵐ y ∂(m.η : Measure Coord),
    -1 ≤ physical y ∧ c.ρ * physical y ≤ 1 ∧
    gain m.P (physical y) = c.ρ*failure m.P*physical y := by
  filter_upwards [c.price.equality, physical_lower m.support] with y he hx
  refine ⟨hx,?_,he⟩
  have hh : gain m.P (physical y) ≤ failure m.P := sub_le_self _ measureReal_nonneg
  apply (mul_le_mul_iff_left₀ m.lower).mp
  linarith only [hh,he]

theorem positive_window (c : Contact m) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ c.ρ) :
    z ≤ positiveWindow m.P c.ρ z := by
  have h := c.price.upper (x := -(z/c.ρ)) (by
    have hh := (div_le_one c.pos).mpr hz'
    linarith)
  have he : {x | 0 ≤ c.ρ*x ∧ c.ρ*x < z} = Iio (z/c.ρ) \ Iio 0 := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_Iio, not_lt, lt_div_iff₀ c.pos]
    rw [mul_comm x, mul_nonneg_iff_of_pos_left c.pos, and_comm]
  rw [positiveWindow, he, measureReal_sdiff (Iio_subset_Iio (div_nonneg hz c.pos.le))
    measurableSet_Iio, le_div_iff₀ m.lower]
  rw [gain, neg_neg, mul_neg, mul_comm c.ρ, mul_assoc, mul_div_cancel₀ _ c.pos.ne'] at h
  unfold failure at *
  linarith

end Contact

end

end LargeKT.Canonical

