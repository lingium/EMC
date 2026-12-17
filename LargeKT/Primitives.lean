module

public import LargeKT.ZeroBias

/-! One-sided primitives and their exact segment integrals. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set

namespace LargeKT.Canonical

noncomputable section

theorem segment_interval (g : ℝ → ℝ) (x z : ℝ) :
    z * linearAverage g x z = ∫ y in x..x+z, g y := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) g z x
  rw [smul_eq_mul, mul_zero, add_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at h
  simp_rw [mul_comm z _] at h
  simpa only [linearAverage, segment, mul_comm] using h

theorem Primitive.of_deriv {f g : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (-g x) x) : Primitive f g := by
  intro x z
  rw [segment_interval]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x => -g x)
    (fun t _ => hd t) (hg.neg.intervalIntegrable (μ := volume) x (x+z))
  rw [intervalIntegral.integral_neg] at he
  linarith

theorem Primitive.cut {f g : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (-g x) x) (a : ℝ) :
    Primitive ((Iio a).indicator (fun x => f x - f a)) ((Iio a).indicator g) := by
  have hu (x : ℝ) : ∫ y in x..a, (Iio a).indicator g y =
      (Iio a).indicator (fun x => f x - f a) x := by
    rcases lt_or_ge x a with h | h
    · rw [indicator_of_mem (show x ∈ Iio a from h)]
      have he := Primitive.of_deriv hg hd x (a-x)
      rw [segment_interval, add_sub_cancel] at he
      rw [← he, intervalIntegral.integral_of_le h.le, intervalIntegral.integral_of_le h.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (fun y hy => indicator_of_mem hy.2 _)
    · rw [indicator_of_notMem (show x ∉ Iio a from not_lt.mpr h), intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le h]
      have hz : ∫ y in Ioc a x, (Iio a).indicator g y = 0 := by
        refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) ?_).trans (by simp)
        exact fun y hy => indicator_of_notMem (not_lt.mpr hy.1.le) _
      rw [hz, neg_zero]
  have hi (x y : ℝ) : IntervalIntegrable ((Iio a).indicator g) volume x y := by
    have h := hg.intervalIntegrable (μ := volume) x y
    exact ⟨h.1.indicator measurableSet_Iio, h.2.indicator measurableSet_Iio⟩
  intro x z
  rw [segment_interval, ← hu, ← hu, eq_sub_iff_add_eq]
  exact intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)

def below (a : ℝ) := (Iio a).indicator (1 : ℝ → ℝ)

def shortfall (a : ℝ) (x : ℝ) := (a-x) * below a x

theorem below_formula (a x : ℝ) : below a x = if x < a then 1 else 0 := by
  by_cases hx : x < a <;> simp [below,hx]

theorem below_int (a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (below a) μ :=
  (integrable_const _).indicator measurableSet_Iio

theorem below_average (a : ℝ) (μ : Measure ℝ) : ∫ x, below a x ∂μ = μ.real (Iio a) :=
  integral_indicator_one measurableSet_Iio

theorem below_nonneg (a x : ℝ) : 0 ≤ below a x := by rw [below_formula]; split <;> norm_num

theorem below_le (a x : ℝ) : below a x ≤ 1 := by rw [below_formula]; split <;> norm_num

theorem below_measurable (a : ℝ) : Measurable (below a) := measurable_one.indicator measurableSet_Iio

theorem shortfall_primitive (a : ℝ) : Primitive (shortfall a) (below a) := by
  have he : shortfall a = (Iio a).indicator (fun x => -x - -a) := by
    funext x
    by_cases hx : x < a <;> simp [shortfall,below_formula,hx]; ring
  rw [he, below]
  exact Primitive.cut (f := fun x => -x) continuous_const (fun x => (hasDerivAt_id' x).neg) a

theorem shortfall_cont (a : ℝ) : Continuous (shortfall a) := by
  have h : shortfall a = fun x => max 0 (a-x) := by
    funext x
    rw [shortfall, below_formula]
    split <;> simp <;> linarith
  rw [h]
  fun_prop

theorem shortfall_bound (a x : ℝ) : |shortfall a x| ≤ |a|+|x| := by
  rw [shortfall, abs_mul, abs_of_nonneg (below_nonneg ..)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (below_le _ _)).trans (abs_sub _ _)

def shortExp (s x : ℝ) := (Real.exp (-s*x)-1) * below 0 x
def tiltBelow (s x : ℝ) := Real.exp (-s*x) * below 0 x

theorem fullExp_primitive (s : ℝ) :
    Primitive (fun x => Real.exp (-s*x)) (fun x => s*Real.exp (-s*x)) := by
  apply Primitive.of_deriv (by fun_prop)
  intro x
  convert ((hasDerivAt_id' x).const_mul (-s)).exp using 1
  ring

theorem shortExp_primitive (s : ℝ) :
    Primitive (shortExp s) (fun x => s * tiltBelow s x) := by
  have he : shortExp s = (Iio 0).indicator (fun x => Real.exp (-s*x) - Real.exp (-s*0)) := by
    funext x
    by_cases hx : x < 0 <;> simp [shortExp, below_formula,hx]
  have hd : (fun x => s * tiltBelow s x) = (Iio 0).indicator (fun x => s*Real.exp (-s*x)) := by
    funext x
    by_cases hx : x < 0 <;> simp [tiltBelow, below_formula,hx]
  rw [he, hd]
  refine Primitive.cut (f := fun x => Real.exp (-s*x)) (by fun_prop) ?_ 0
  intro x
  convert ((hasDerivAt_id' x).const_mul (-s)).exp using 1
  ring

variable {P : ProbabilityMeasure ℝ} {f g : ℝ → ℝ}

theorem Primitive.avg (h : Primitive f g) (P : ProbabilityMeasure ℝ) (z : ℝ) :
    z * jumpAverage P g z = ∫ x, f x - f (x+z) ∂(P : Measure ℝ) := by
  rw [jumpAverage, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => h x z)

theorem jumpAverage_zero (P : ProbabilityMeasure ℝ) (g : ℝ → ℝ) :
    jumpAverage P g 0 = ∫ x, g x ∂(P : Measure ℝ) := by
  simp [jumpAverage,linearAverage]

theorem below_shift_integral (P : ProbabilityMeasure ℝ) (z a : ℝ) :
    (∫ x, below a (x+z) ∂(P : Measure ℝ)) = (P : Measure ℝ).real (Iio (a-z)) := by
  have h : (fun x => below a (x+z)) = below (a-z) := by
    funext x
    simp only [below_formula, lt_sub_iff_add_lt]
  rw [h,below_average]

end

end LargeKT.Canonical

