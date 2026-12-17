module

public import LargeKT.Marked
public import LargeKT.Envelope
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The exact law of a finite-slice score with one independent Gaussian term. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LargeKT

noncomputable section

variable {n k : ℕ} {σ : ℝ}

def shiftedGaussian (σ z : ℝ) : Measure ℝ := gaussianReal z (NNReal.mk (σ^2) (sq_nonneg _))

instance (σ z : ℝ) : IsProbabilityMeasure (shiftedGaussian σ z) := by
  exact instIsProbabilityMeasureGaussianReal z (NNReal.mk (σ^2) (sq_nonneg _))

theorem gaussian_halfline (hs : 0 ≤ σ) (z : ℝ) :
    (shiftedGaussian σ z).real (Set.Ici 0) = success σ z := by
  rcases hs.eq_or_lt with he | hpos
  · subst σ
    have hzero : shiftedGaussian 0 z = Measure.dirac z := by
      unfold shiftedGaussian
      rw [show (NNReal.mk (0^2) (sq_nonneg _)) = 0 by ext; simp, gaussianReal_zero_var]
    simp [success, hzero, measureReal_def,
      Set.indicator_apply]
    split <;> simp_all
  · have hmap : (gaussianReal 0 1).map (fun x => z - σ * x) = shiftedGaussian σ z := by
      rw [show (fun x : ℝ => z - σ * x) = (fun x => z - x) ∘ (fun x => σ * x) by rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_const_sub, mul_zero, sub_zero, mul_one]
      rfl
    rw [← hmap, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ici,
      success, ite_eq_left hpos, normalCDF, measureReal_def]
    congr 2
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, le_div_iff₀ hpos]
    rw [sub_nonneg, mul_comm]

def mixtureMeasure (n k : ℕ) (σ : ℝ) (f : Edge → ℝ) : Measure ℝ :=
  ((n.choose k : ℝ≥0∞)⁻¹) • ∑ E ∈ slice n k, shiftedGaussian σ (f E)

theorem mixture_probability (hkn : k ≤ n) (σ : ℝ) (f : Edge → ℝ) :
    IsProbabilityMeasure (mixtureMeasure n k σ f) := by
  constructor
  rw [mixtureMeasure, smul_apply, smul_eq_mul, sum_apply]
  simp only [measure_univ, sum_const, nsmul_eq_mul, mul_one, card_slice]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.choose_pos hkn).ne') (by simp)

def mixture (n k : ℕ) (σ : ℝ) (f : Edge → ℝ) : ProbabilityMeasure ℝ :=
  if h : k ≤ n then ⟨mixtureMeasure n k σ f, mixture_probability h σ f⟩
  else ⟨Measure.dirac 0, inferInstance⟩

theorem mixture_eq (hkn : k ≤ n) (σ : ℝ) (f : Edge → ℝ) :
    (mixture n k σ f : Measure ℝ) = mixtureMeasure n k σ f := by
  simp [mixture, hkn]

theorem mixture_halfline (hkn : k ≤ n) (hs : 0 ≤ σ) (f : Edge → ℝ) :
    av (slice n k) (fun E => success σ (f E)) = (mixture n k σ f : Measure ℝ).real (Set.Ici 0) := by
  rw [mixture_eq hkn, measureReal_def, mixtureMeasure, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, sum_apply,
    ENNReal.toReal_sum (fun i _ => measure_ne_top (shiftedGaussian σ (f i)) (Set.Ici 0)), av, card_slice, div_eq_inv_mul]
  exact congrArg _ (sum_congr rfl fun E _ => (gaussian_halfline hs (f E)).symm)

theorem mixture_fourier (hkn : k ≤ n) (σ u : ℝ) (f : Edge → ℝ) :
    charFun (mixture n k σ f : Measure ℝ) u =
      Complex.exp (-(σ : ℂ)^2 * (u : ℂ)^2 / 2) *
        sliceMean n k (fun E => Complex.exp ((f E : ℂ) * u * Complex.I)) := by
  rw [mixture_eq hkn, mixtureMeasure, charFun_apply_real, integral_smul_measure,
    integral_finsetSum_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  · rw [sliceMean, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul _ (n.choose k : ℂ)]
    conv_rhs => rw [mul_left_comm, mul_sum]
    congr 1
    apply sum_congr rfl
    intro E _
    rw [← charFun_apply_real, shiftedGaussian, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    simp
    ring
  · intro E _
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    simpa using (Complex.norm_exp_ofReal_mul_I (u * x)).le

end

end LargeKT
