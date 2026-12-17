module

public import LargeKT.JumpFourier

/-!
# The zero-bias identity

Differentiating the characteristic function identifies two finite positive measures.
This also gives integration by parts for nonsmooth test functions at their actual atoms.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

variable {P : ProbabilityMeasure ℝ} {m : ℝ} {R : VarianceMeasure}

theorem Exponential.interior (h : Exponential P) (t : ℝ) :
    t ∈ interior (integrableExpSet id (P : Measure ℝ)) := by
  have he : integrableExpSet id (P:Measure ℝ) = Set.univ := Set.eq_univ_of_forall h
  rw [he, interior_univ]
  exact Set.mem_univ _

theorem Exponential.first (h : Exponential P) :
    Integrable (fun x => x) (P : Measure ℝ) := by
  simpa only [id_eq, pow_one] using integrable_pow_of_mem_interior_integrableExpSet (h.interior 0) 1

theorem Exponential.second (h : Exponential P) :
    Integrable (fun x => x^2) (P : Measure ℝ) :=
  integrable_pow_of_mem_interior_integrableExpSet (h.interior 0) 2

theorem Exponential.shiftSq (h : Exponential P) (m : ℝ) :
    Integrable (fun x => (x-m)^2) (P : Measure ℝ) := by
  simp only [sub_sq]
  exact (h.second.sub ((h.first.const_mul 2).mul_const m)).add (integrable_const _)

theorem Exponential.expFirst (h : Exponential P) (t : ℝ) :
    Integrable (fun x => x * Real.exp (t*x)) (P : Measure ℝ) := by
  simpa only [id_eq, pow_one] using
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (h.interior t) 1

theorem JumpLaw.first_wave (h : JumpLaw P m R) (t : ℝ) :
    Complex.I * (∫ x, (x:ℂ) * wave t x ∂(P : Measure ℝ)) =
      charFun (P : Measure ℝ) t * ((m:ℂ)*Complex.I - (t:ℂ) * varianceFourier R t) := by
  have hi : MemLp id (↑(1:ℕ)) (P : Measure ℝ) := by
    rw [Nat.cast_one, memLp_one_iff_integrable]
    exact h.exp.first
  rw [← (h.deriv t).deriv, ← iteratedDeriv_one, iteratedDeriv_charFun hi]
  simp only [pow_one, wave, mul_comm (t:ℂ)]

theorem JumpLaw.mean (h : JumpLaw P m R) : ∫ x, x ∂(P : Measure ℝ) = m := by
  have hh := h.first_wave 0
  simp only [wave, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    integral_complex_ofReal (f := fun x : ℝ => x), charFun_zero, probReal_univ, Complex.ofReal_one, sub_zero, one_mul] at hh
  apply Complex.ofReal_injective
  exact mul_left_cancel₀ Complex.I_ne_zero (hh.trans (mul_comm ..))

def bias (P : ProbabilityMeasure ℝ) (m : ℝ) : Measure ℝ :=
  (((P : Measure ℝ).withDensity (fun x => ENNReal.ofReal ((x-m)^2))).prod segment).map
    (fun q => m + q.2*(q.1-m))

def jumpSpread (P : ProbabilityMeasure ℝ) (R : VarianceMeasure) : Measure ℝ :=
  ((R : Measure ℝ).prod ((P : Measure ℝ).prod segment)).map
    (fun q => q.2.1 + q.2.2*q.1)

instance (P : ProbabilityMeasure ℝ) (R : VarianceMeasure) :
    IsFiniteMeasure (jumpSpread P R) := by unfold jumpSpread; infer_instance

theorem bias_finite (h : Exponential P) (m : ℝ) : IsFiniteMeasure (bias P m) := by
  have := isFiniteMeasure_withDensity_ofReal (h.shiftSq m).hasFiniteIntegral
  unfold bias
  infer_instance

def linearAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (x z : ℝ) := ∫ u, g (x + u*z) ∂segment

def jumpAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ProbabilityMeasure ℝ) (g : ℝ → E) (z : ℝ) :=
  ∫ x, linearAverage g x z ∂(P : Measure ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

theorem bias_integral (h : Exponential P) {g : ℝ → E} (hg : Measurable g)
    (hi : Integrable g (bias P m)) :
    (∫ x, g x ∂bias P m) =
      ∫ x, (x-m)^2 • linearAverage g m (x-m) ∂(P : Measure ℝ) := by
  have := isFiniteMeasure_withDensity_ofReal (h.shiftSq m).hasFiniteIntegral
  unfold bias at hi ⊢
  have hx := hi.comp_measurable (by fun_prop)
  simp only [Function.comp_def] at hx
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable, integral_prod _ hx,
    integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), linearAverage]

theorem spread_integral {g : ℝ → E} (hg : Measurable g) (hi : Integrable g (jumpSpread P R)) :
    (∫ x, g x ∂jumpSpread P R) = ∫ z, jumpAverage P g z ∂(R : Measure ℝ) := by
  unfold jumpSpread at hi ⊢
  have hx := hi.comp_measurable (by fun_prop)
  simp only [Function.comp_def] at hx
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable, integral_prod _ hx]
  refine integral_congr_ae (hx.prod_right_ae.mono fun z hz => ?_)
  exact integral_prod _ hz

theorem wave_average (t x z : ℝ) : linearAverage (wave t) x z = wave t x * avgWave t z := by
  rw [linearAverage, avgWave, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only [wave]
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem spread_char (P : ProbabilityMeasure ℝ) (R : VarianceMeasure) (t : ℝ) :
    charFun (jumpSpread P R) t = charFun (P:Measure ℝ) t * varianceFourier R t := by
  rw [wave_char, spread_integral (by unfold wave; fun_prop) (wave_int ..)]
  simp only [jumpAverage, wave_average, integral_mul_const]
  rw [integral_const_mul, wave_char, varianceFourier]


private theorem bias_wave (h : Exponential P) (m t : ℝ) :
    (t:ℂ) * Complex.I * charFun (bias P m) t =
      ∫ x, ((x:ℂ)-m) * (wave t x - wave t m) ∂(P : Measure ℝ) := by
  have := bias_finite h m
  rw [wave_char, bias_integral h (by unfold wave; fun_prop) (wave_int ..), ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [Complex.real_smul, wave_average]
  have he : wave t x - wave t m = wave t m * (wave t (x-m) - 1) := by
    have heq : wave t m * wave t (x-m) = wave t x := by
      unfold wave
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [mul_sub,heq,mul_one]
  rw [he, ← avgWave_eq]
  push_cast
  ring

theorem JumpLaw.bias_eq (h : JumpLaw P m R) : bias P m = jumpSpread P R := by
  have := bias_finite h.exp m
  have hne (t : ℝ) (ht : t ≠ 0) : charFun (bias P m) t = charFun (jumpSpread P R) t := by
    apply mul_left_cancel₀ (mul_ne_zero (show (t:ℂ) ≠ 0 by exact_mod_cast ht) Complex.I_ne_zero)
    rw [bias_wave h.exp, spread_char]
    have h1 := h.first_wave t
    have h2 : Integrable (fun x : ℝ => (x:ℂ)) (P : Measure ℝ) := h.exp.first.ofReal
    have h3 := wave_int t (P : Measure ℝ)
    have h4 : Integrable (fun x : ℝ => (x:ℂ) * wave t x) (P : Measure ℝ) :=
      h2.mul_bdd h3.aestronglyMeasurable (Eventually.of_forall fun x => (wave_norm _ _).le)
    have hsub : Integrable (fun x : ℝ => (x:ℂ)*wave t x - (m:ℂ)*wave t x) (P:Measure ℝ) :=
      h4.sub (h3.const_mul _)
    have hsub' : Integrable (fun x : ℝ => (x:ℂ)*wave t m - (m:ℂ)*wave t m) (P:Measure ℝ) :=
      (h2.mul_const _).sub (integrable_const _)
    have heq (x : ℝ) : ((x:ℂ)-m)*(wave t x - wave t m) =
        ((x:ℂ)*wave t x - (m:ℂ)*wave t x) - ((x:ℂ)*wave t m - (m:ℂ)*wave t m) := by ring
    simp_rw [heq]
    rw [integral_sub hsub hsub', integral_sub h4 (h3.const_mul _),
      integral_sub (h2.mul_const _) (integrable_const _), integral_const_mul,
      integral_mul_const, integral_const, probReal_univ, one_smul, ← wave_char,
      integral_complex_ofReal (f := fun x : ℝ => x), h.mean]
    have hh := congrArg (fun z => -Complex.I * z) h1
    rw [← mul_assoc, neg_mul, ← sq, Complex.I_sq] at hh
    linear_combination hh - (m:ℂ) * charFun (P : Measure ℝ) t * Complex.I_sq
  apply Measure.ext_of_charFun
  funext t
  rcases eq_or_ne t 0 with rfl | hn
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((continuous_charFun.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      ((continuous_charFun.tendsto 0).mono_left nhdsWithin_le_nhds)
      (show charFun (bias P m) =ᶠ[𝓝[>] 0] charFun (jumpSpread P R) from
        (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono fun t ht => hne t ht.ne')
  · exact hne _ hn

/-- A decreasing primitive may have a corner. Its chosen derivative only enters
    a zero-length segment when the canonical measure has a Gaussian atom. -/
def Primitive (f g : ℝ → ℝ) : Prop :=
  ∀ x z, z * linearAverage g x z = f x - f (x+z)

theorem JumpLaw.parts (h : JumpLaw P m R) {f g : ℝ → ℝ} (hfg : Primitive f g)
    (hg : Measurable g) (hi : Integrable g (jumpSpread P R))
    (hf : Integrable (fun x => (m-x) * f x) (P : Measure ℝ)) :
    ∫ x, (m-x) * f x ∂(P : Measure ℝ) = ∫ z, jumpAverage P g z ∂(R : Measure ℝ) := by
  rw [← spread_integral hg hi, ← h.bias_eq]
  rw [← h.bias_eq] at hi
  rw [bias_integral h.exp hg hi]
  have heq (x : ℝ) : (x-m)^2 • linearAverage g m (x-m) =
      (m-x) * f x + (x-m) * f m := by
    rw [smul_eq_mul, sq, mul_assoc, hfg, add_sub_cancel]
    ring
  simp_rw [heq]
  have hdiff : Integrable (fun x => x-m) (P : Measure ℝ) := h.exp.first.sub (integrable_const _)
  rw [integral_add hf (hdiff.mul_const _), integral_mul_const,
    integral_sub h.exp.first (integrable_const _), h.mean, integral_const, probReal_univ, one_smul,
    sub_self, zero_mul, add_zero]

theorem jumpAverage_integrable {g : ℝ → ℝ} (hi : Integrable g (jumpSpread P R)) :
    Integrable (jumpAverage P g) (R : Measure ℝ) := by
  unfold jumpSpread at hi
  have hx := hi.comp_measurable (by fun_prop)
  exact hx.integral_prod_left.congr <| hx.prod_right_ae.mono fun z hz => integral_prod _ hz


theorem JumpLaw.spread_exp (h : JumpLaw P m R) (t : ℝ) :
    Integrable (fun x => Real.exp (t*x)) (jumpSpread P R) := by
  obtain ⟨M,hM⟩ := h.bound
  let C := Real.exp (|t| * M)
  unfold jumpSpread
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have hi := (((h.exp t).comp_fst segment).comp_snd (R : Measure ℝ)).mul_const C
  refine hi.mono' (by fun_prop) ?_
  rw [Measure.ae_prod_iff_ae_ae (by exact measurableSet_le (by fun_prop) (by fun_prop))]
  filter_upwards [hM] with z hz
  rw [Measure.ae_prod_iff_ae_ae (by exact measurableSet_le (by fun_prop) (by fun_prop))]
  refine Eventually.of_forall fun x => ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
  change ‖Real.exp (t*(x+u*z))‖ ≤ Real.exp (t*x) * C
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  have h1 : |u*z| ≤ M := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg z) hu.2).trans hz
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)

end

end LargeKT.Canonical

