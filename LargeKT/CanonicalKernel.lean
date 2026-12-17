module

public import LargeKT.ScalarCharacteristic
public import LargeKT.Barrier

/-!
# Compact coordinates and the characteristic exponent of the canonical measure

Use the coordinate `y = x/(1+|x|)`. Negative jumps are bounded below by `-1`, so
their coordinates are at least `-1/2`. Define the kernel on all of `[-1,1]` to
avoid piecewise truncation in the scaling map. A support condition specifies the
allowed negative jumps.
-/

@[expose] public section

open Filter Topology Finset MeasureTheory

namespace LargeKT.Canonical

noncomputable section

abbrev Coord := Set.Icc (-1 : ℝ) 1

def coord (x : ℝ) : Coord := ⟨x / (1 + |x|), by
  have h : 0 < 1 + |x| := by positivity
  rw [Set.mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith [le_abs_self x, neg_le_abs x]⟩

def raw (u x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * u * Complex.I) - 1 - (x : ℂ) * u * Complex.I

def smallKernel (u x : ℝ) : ℂ :=
  if x = 0 then -(u : ℂ)^2 / 2 else raw u x / (x : ℂ)^2

private theorem small_error {u x : ℝ} (h : |x| * |u| ≤ 1) :
    ‖smallKernel u x - (-(u : ℂ)^2 / 2)‖ ≤ |x| * |u|^3 := by
  by_cases hx : x = 0
  · simp [smallKernel, hx]
  have hu : ‖(x : ℂ)*u*Complex.I‖ = |x| * |u| := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hh := Complex.exp_bound (n := 3) (hu.trans_le h) (by decide)
  rw [hu] at hh
  norm_num [sum_range_succ, Nat.factorial] at hh
  have heq : smallKernel u x - (-(u : ℂ)^2 / 2) =
      (Complex.exp ((x : ℂ) * u * Complex.I) -
        (1 + (x : ℂ)*u*Complex.I + ((x : ℂ)*u*Complex.I)^2 / 2)) / (x : ℂ)^2 := by
    rw [smallKernel, ite_eq_right hx, raw]
    have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    rw [mul_pow, Complex.I_sq]
    field_simp
    ring
  rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (sq_pos_of_ne_zero (abs_ne_zero.mpr hx))]
  linarith [show 0 ≤ (|x| * |u|)^3 by positivity]

private theorem continuous_smallKernel : Continuous smallKernel.uncurry := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u,x⟩
  by_cases hx : x = 0
  · subst x
    have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,0), |p.2| * |p.1| ≤ 1 := by
      have hc : Continuous (fun p : ℝ × ℝ => |p.2| * |p.1|) := by fun_prop
      exact ((hc.tendsto (u,0)).eventually_lt_const (by simp : |(0:ℝ)| * |u| < 1)).mono
        (fun _ h => h.le)
    have hlim : Tendsto (fun p : ℝ × ℝ => |p.2| * |p.1|^3) (𝓝 (u,0)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ => |p.2| * |p.1|^3) := by fun_prop
      simpa using hc.tendsto (u,0)
    have h₁ : Tendsto (fun p : ℝ × ℝ => smallKernel p.1 p.2 - (-(p.1 : ℂ)^2 / 2))
        (𝓝 (u,0)) (𝓝 0) :=
      squeeze_zero_norm' (hsmall.mono fun _ h => small_error h) hlim
    have h₂ : Continuous (fun p : ℝ × ℝ => -(p.1 : ℂ)^2 / 2) := by fun_prop
    have h₃ := h₁.add (h₂.tendsto (u,0))
    simp only [sub_add_cancel, zero_add] at h₃
    change Tendsto _ _ (𝓝 (smallKernel u 0))
    rw [show smallKernel u 0 = -(u : ℂ)^2 / 2 by simp [smallKernel]]
    exact h₃
  · have he : smallKernel.uncurry =ᶠ[𝓝 (u,x)]
        fun p : ℝ × ℝ => raw p.1 p.2 / (p.2 : ℂ)^2 := by
      filter_upwards [(continuous_snd.continuousAt.eventually_ne hx)] with p hp
      exact ite_eq_right hp
    apply ContinuousAt.congr _ he.symm
    unfold raw
    fun_prop (disch := simp [hx])

def scaledOscillation (v y : ℝ) : ℂ :=
  (y : ℂ) * (Complex.exp (↑(v/y) * Complex.I) - 1)

private theorem continuous_scaledOscillation : Continuous scaledOscillation.uncurry := by
  rw [continuous_iff_continuousAt]
  rintro ⟨v,y⟩
  by_cases hy : y = 0
  · subst y
    have hlim : Tendsto (fun p : ℝ × ℝ => |p.2| * 2) (𝓝 (v,0)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ => |p.2| * 2) := by fun_prop
      simpa using hc.tendsto (v,0)
    change Tendsto _ _ (𝓝 (scaledOscillation v 0))
    rw [show scaledOscillation v 0 = 0 by simp [scaledOscillation]]
    refine squeeze_zero_norm' (Eventually.of_forall fun p => ?_) hlim
    change ‖scaledOscillation p.1 p.2‖ ≤ _
    rw [scaledOscillation, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
  · unfold Function.uncurry scaledOscillation
    fun_prop (disch := simp [hy])


def innerPart (u y : ℝ) := smallKernel u (y / max (1/2) (1-|y|))

def outerPart (u y : ℝ) :=
  (scaledOscillation (y*u) (1-|y|) - (y : ℂ)*u*Complex.I) / ((max (1/2) |y| : ℝ) : ℂ)

def exponentKernel (u : ℝ) (x : Coord) : ℂ :=
  if |x.val| ≤ 1/2 then innerPart u x.val else outerPart u x.val

private theorem outerPart_formula {y : ℝ} (hy : 1/2 ≤ |y|) (hy' : |y| < 1) (u : ℝ) :
    outerPart u y = raw u (y / (1-|y|)) * (↑(1-|y| : ℝ) / ↑|y| : ℂ) := by
  have hz : (↑(1-|y| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hy').ne'
  have hz' : (↑|y| : ℂ) ≠ 0 := by exact_mod_cast (show (0:ℝ) < |y| by linarith).ne'
  rw [outerPart, max_eq_right hy, scaledOscillation, raw, ← div_mul_eq_mul_div,
    Complex.ofReal_mul, Complex.ofReal_div]
  field_simp

private theorem parts_agree {y : ℝ} (hy : |y| = 1/2) (u : ℝ) :
    innerPart u y = outerPart u y := by
  have h1 : 1 - |y| = 1 / 2 := by linarith
  rw [outerPart_formula hy.ge (by linarith), innerPart, max_eq_right h1.ge, h1, hy]
  have hz : |y / (1/2)| = 1 := by rw [abs_div, hy]; norm_num
  have hn : y / (1/2) ≠ 0 := abs_pos.mp (by rw [hz]; norm_num)
  have he : (↑(y / (1/2) : ℝ) : ℂ)^2 = 1 := by
    exact_mod_cast (show (y / (1/2)) ^ 2 = 1 by rw [← sq_abs, hz]; norm_num)
  rw [smallKernel, ite_eq_right hn, he, div_one, div_self (by norm_num), mul_one]

theorem exponentKernel_continuous : Continuous exponentKernel.uncurry := by
  let y := fun p : ℝ × Coord => p.2.val
  have hy : Continuous y := by unfold y; fun_prop
  have hi : Continuous (fun p : ℝ × Coord => innerPart p.1 (y p)) := by
    have hh : Continuous (fun p : ℝ × Coord => (p.1, y p / max (1/2) (1-|y p|))) := by
      fun_prop (disch := intro z; exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left ..)).ne')
    exact continuous_smallKernel.comp hh
  have ho : Continuous (fun p : ℝ × Coord => outerPart p.1 (y p)) := by
    have hh : Continuous (fun p : ℝ × Coord => scaledOscillation (y p*p.1) (1-|y p|)) :=
      continuous_scaledOscillation.comp (show Continuous (fun p : ℝ × Coord =>
        (y p*p.1, 1-|y p|)) by fun_prop)
    have hne (p : ℝ × Coord) : (↑(max (1/2) |y p| : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left (1/2) |y p|)).ne'
    exact (hh.sub (by fun_prop)).div (by fun_prop) hne
  exact hi.if_le ho hy.abs continuous_const (fun p h => parts_agree h p.1)

@[simp] theorem kernel_gaussian (u : ℝ) :
    exponentKernel u (coord 0) = -(u : ℂ)^2 / 2 := by
  simp [exponentKernel, coord, innerPart, smallKernel]

def infinity : Coord := ⟨1, by norm_num⟩

@[simp] theorem kernel_infinity (u : ℝ) :
    exponentKernel u infinity = -(u : ℂ) * Complex.I := by
  norm_num [exponentKernel, infinity, outerPart, scaledOscillation]

theorem coord_abs (x : ℝ) : |(coord x).val| = |x| / (1+|x|) := by
  simp [coord, abs_div, abs_of_pos (by positivity : 0 < 1 + |x|)]

theorem coord_gap (x : ℝ) : 1 - |(coord x).val| = 1 / (1+|x|) := by
  rw [coord_abs]
  field_simp
  ring

theorem coord_inverse (x : ℝ) : (coord x).val / (1 - |(coord x).val|) = x := by
  rw [coord_gap]
  unfold coord
  dsimp
  field_simp

theorem kernel_finite (u x : ℝ) :
    (jumpEnergy x : ℂ) * exponentKernel u (coord x) = raw u x := by
  by_cases hx : x = 0
  · simp [hx, raw]
  have hp : 0 < 1 + |x| := by positivity
  have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hxa : (↑|x| : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hx).ne'
  have h : |(coord x).val| ≤ 1/2 ↔ |x| ≤ 1 := by
    rw [coord_abs, div_le_iff₀ hp]
    constructor <;> intro h <;> linarith
  unfold exponentKernel
  split
  · rename_i hs
    have hs' := h.mp hs
    have hE : jumpEnergy x = x^2 := by
      rw [jumpEnergy, min_eq_left]
      nlinarith [sq_abs x, abs_nonneg x]
    rw [innerPart, max_eq_right (by linarith : 1/2 ≤ 1 - |(coord x).val|), coord_inverse,
      smallKernel, ite_eq_right hx, hE, Complex.ofReal_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc)]
  · rename_i hs
    have hs' : 1 < |x| := lt_of_not_ge (mt h.mpr hs)
    have hE : jumpEnergy x = |x| := by
      rw [jumpEnergy, min_eq_right]
      nlinarith [sq_abs x]
    have hsmall : |(coord x).val| < 1 := by rw [coord_abs, div_lt_one hp]; linarith
    rw [outerPart_formula (not_le.mp hs).le hsmall, coord_inverse, coord_gap, coord_abs, hE]
    have hpc : ((↑(1+|x| : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    field_simp


/-- The continuous extension of `unitTest` to the compact interval. -/
def gapTest (y : Coord) := unitTest (y.val / max (1/3) (1-|y.val|))

theorem gapTest_continuous : Continuous gapTest := by
  unfold gapTest unitTest
  fun_prop (disch := intro x; exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (le_max_left ..)).ne')

private theorem unitTest_of_abs {x : ℝ} (hx : 2 ≤ |x|) : unitTest x = 1 := by
  have h := abs_sub_abs_le_abs_sub x 1
  rw [abs_one] at h
  exact min_eq_left (by linarith)

theorem gapTest_coord (x : ℝ) : gapTest (coord x) = unitTest x := by
  unfold gapTest
  rcases le_total (1/3) (1-|(coord x).val|) with h | h
  · rw [max_eq_right h, coord_inverse]
  · rw [max_eq_left h, unitTest_of_abs, unitTest_of_abs]
    · rw [coord_gap, div_le_iff₀ (by positivity)] at h
      linarith
    · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1/3), le_div_iff₀ (by norm_num)]
      linarith

abbrev EnergyMeasure := FiniteMeasure Coord

/-- The last term in the exponent is the contribution of the external Poisson variable. -/
def characteristic (η : EnergyMeasure) (r u : ℝ) : ℂ :=
  Complex.exp ((∫ y, exponentKernel u y ∂(η : Measure Coord)) +
    (Barrier.intensity : ℂ) * (Complex.exp (-(r : ℂ)*u*Complex.I) - 1))

theorem continuous_characteristic (η : EnergyMeasure) (r : ℝ) :
    Continuous (characteristic η r) := by
  have hint : Continuous (fun u => ∫ y, exponentKernel u y ∂(η : Measure Coord)) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := (η : Measure Coord)) (f := exponentKernel) exponentKernel_continuous isCompact_univ
  exact (hint.add (by fun_prop)).cexp

theorem kernel_continuous (u : ℝ) : Continuous (exponentKernel u) :=
  exponentKernel_continuous.comp (continuous_const.prodMk continuous_id)

theorem characteristic_tendsto {η : ℕ → EnergyMeasure} {r : ℕ → ℝ}
    {ν : EnergyMeasure} {s : ℝ} (hη : Tendsto η atTop (𝓝 ν)) (hr : Tendsto r atTop (𝓝 s)) (u : ℝ) :
    Tendsto (fun j => characteristic (η j) (r j) u) atTop (𝓝 (characteristic ν s u)) := by
  have hi := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hη
    (BoundedContinuousFunction.mkOfCompact ⟨exponentKernel u, kernel_continuous u⟩)
  have he : Continuous (fun r : ℝ => (Barrier.intensity : ℂ) *
      (Complex.exp (-(r : ℂ)*u*Complex.I) - 1)) := by fun_prop
  exact (hi.add ((he.tendsto s).comp hr)).cexp

end

end LargeKT.Canonical

