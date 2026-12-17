module

public import LargeKT.Cloud

/-!
# Finite packets of jumps

A packet records a finite measure of physical jumps, the net compensation, and
the corresponding part of the canonical measure. Pure drift is allowed.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

def logFourier (η : EnergyMeasure) (t : ℝ) :=
  ∫ y, exponentKernel t y ∂(η : Measure Coord)

theorem logFourier_add (η ξ : EnergyMeasure) (t : ℝ) :
    logFourier (η+ξ) t = logFourier η t + logFourier ξ t := by
  have hi (ν : EnergyMeasure) : Integrable (exponentKernel t) (ν : Measure Coord) :=
    (kernel_continuous t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [logFourier, FiniteMeasure.toMeasure_add, integral_add_measure (hi _) (hi _)]
  rfl

theorem logFourier_mul (a : ℝ≥0) (η : EnergyMeasure) (t : ℝ) :
    logFourier (a • η) t = (a : ℂ) * logFourier η t := by
  rw [logFourier, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul, logFourier]

theorem Supported.add {η ξ : EnergyMeasure} {r : ℝ} (h : Supported η r) (h' : Supported ξ r) :
    Supported (η+ξ) r := by
  rw [Supported, FiniteMeasure.toMeasure_add, ae_add_measure_iff]
  exact ⟨h,h'⟩

theorem Supported.mul {η : EnergyMeasure} {r : ℝ} (h : Supported η r) (a : ℝ≥0) :
    Supported (a • η) r := by
  rw [Supported, FiniteMeasure.toMeasure_smul]
  exact Measure.ae_smul_measure h a

structure Packet where
  part : EnergyMeasure
  rate : FiniteMeasure ℝ
  shift : ℝ
  support : Supported part 1
  fourier : ∀ t : ℝ, logFourier part t = charFun (rate : Measure ℝ) t -
    (rate.mass : ℂ) - (shift : ℂ)*t*Complex.I

namespace Packet

def zero : Packet where
  part := 0
  rate := 0
  shift := 0
  support := by simp [Supported]
  fourier := by simp [logFourier, charFun_apply, FiniteMeasure.mass]

def point (x : ℝ) (h : -1 ≤ x) : Packet where
  part := (jumpEnergy x).toNNReal • atom (coord x)
  rate := ⟨Measure.dirac x, inferInstance⟩
  shift := x
  support := by
    apply Supported.mul
    rw [Supported, atom, FiniteMeasure.toMeasure_mk]
    suffices -1 * (1 - |(coord x).val|) ≤ (coord x).val by simpa using this
    rw [coord_gap]
    change -1 * (1 / (1 + |x|)) ≤ x / (1 + |x|)
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right h (by positivity)
  fourier := by
    intro t
    rw [logFourier_mul, logFourier, atom, FiniteMeasure.toMeasure_mk, integral_dirac,
      Real.coe_toNNReal _ (jumpEnergy_nonneg _), kernel_finite,
      FiniteMeasure.toMeasure_mk, charFun_dirac, Real.inner_apply]
    have h1 : FiniteMeasure.mass (⟨Measure.dirac x, inferInstance⟩ : FiniteMeasure ℝ) = 1 := by
      change (Measure.dirac x Set.univ).toNNReal = 1
      simp
    rw [h1]
    unfold raw
    push_cast
    rfl

def drift : Packet where
  part := atom infinity
  rate := 0
  shift := 1
  support := by simp [Supported, atom, infinity]
  fourier := by
    intro t
    simp [logFourier, atom, kernel_infinity, charFun_apply, FiniteMeasure.mass]

def combine (A B : Packet) : Packet where
  part := A.part + B.part
  rate := A.rate + B.rate
  shift := A.shift + B.shift
  support := A.support.add B.support
  fourier := by
    intro t
    have he : (A.rate+B.rate).mass = A.rate.mass+B.rate.mass := by
      rw [FiniteMeasure.mass, _root_.add_apply]; rfl
    rw [logFourier_add, A.fourier, B.fourier, he, FiniteMeasure.toMeasure_add,
      charFun_apply, charFun_apply, charFun_apply,
      integral_add_measure (wave_integrable _ _) (wave_integrable _ _)]
    push_cast
    ring

def mul (a : ℝ≥0) (A : Packet) : Packet where
  part := a • A.part
  rate := a • A.rate
  shift := a*A.shift
  support := A.support.mul a
  fourier := by
    intro t
    have he : (a • A.rate).mass = a*A.rate.mass := by
      rw [FiniteMeasure.mass, _root_.smul_apply, smul_eq_mul]; rfl
    rw [logFourier_mul, A.fourier, he, FiniteMeasure.toMeasure_smul,
      charFun_apply, charFun_apply, integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.real_smul]
    push_cast
    ring

def profit (P : ProbabilityMeasure ℝ) (A : Packet) := ∫ x, gain P x ∂(A.rate : Measure ℝ)

theorem profit_combine (P : ProbabilityMeasure ℝ) (A B : Packet) :
    profit P (combine A B) = profit P A + profit P B := by
  unfold profit
  dsimp only [combine]
  rw [FiniteMeasure.toMeasure_add, integral_add_measure (gain_integrable ..) (gain_integrable ..)]

theorem profit_mul (P : ProbabilityMeasure ℝ) (a : ℝ≥0) (A : Packet) :
    profit P (mul a A) = a * profit P A := by
  unfold profit
  dsimp only [mul]
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

@[simp] theorem profit_point (P : ProbabilityMeasure ℝ) {x : ℝ} (h : -1 ≤ x) :
    profit P (point x h) = gain P x := by simp [profit, point]

@[simp] theorem profit_drift (P : ProbabilityMeasure ℝ) : profit P drift = 0 := by
  simp [profit, drift]

@[simp] theorem profit_zero (P : ProbabilityMeasure ℝ) : profit P zero = 0 := by
  simp [profit, zero]


private theorem normalized_rate (A : Packet) :
    (A.rate : Measure ℝ) = A.rate.mass • (A.rate.normalize : Measure ℝ) := by
  have h := congrArg FiniteMeasure.toMeasure A.rate.self_eq_mass_smul_normalize
  rw [FiniteMeasure.toMeasure_smul] at h
  exact h

theorem profit_normalized (A : Packet) (P : ProbabilityMeasure ℝ) :
    profit P A = A.rate.mass * (failure P - failure (addLaw A.rate.normalize P)) := by
  rw [profit, normalized_rate, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    gain_average]

theorem fourier_normalized (A : Packet) (t : ℝ) :
    logFourier A.part t = (A.rate.mass : ℂ) * (charFun (A.rate.normalize : Measure ℝ) t - 1) -
      (A.shift : ℂ)*t*Complex.I := by
  rw [A.fourier, normalized_rate, charFun_apply, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul, ← charFun_apply]
  ring

def perturb (W : ProbabilityMeasure ℝ) (A : Packet) (t : ℝ≥0) :=
  cloud W A.rate.normalize (t * A.rate.mass)

theorem perturb_law {W : ProbabilityMeasure ℝ} {η : EnergyMeasure} {r : ℝ} (hW : Law η r W)
    (A : Packet) (t : ℝ≥0) :
    Law (η + t • A.part) r (perturb (W.map (fun x => x + -(t : ℝ) * A.shift)) A t) := by
  intro u
  rw [perturb, cloud_fourier, ProbabilityMeasure.toMeasure_map, charFun_map_add_const, hW,
    Real.inner_apply]
  change Complex.exp (logFourier η u + _) * _ * _ = Complex.exp (logFourier (η+t•A.part) u + _)
  rw [logFourier_add, logFourier_mul, fourier_normalized, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  ring_nf

theorem perturb_error (W : ProbabilityMeasure ℝ) (A : Packet) (t : ℝ≥0) :
    |failure (perturb W A t) - failure W + (t : ℝ) * profit W A| ≤
      (t : ℝ)^2 * (A.rate.mass : ℝ)^2 := by
  have h := cloud_remainder W A.rate.normalize (t * A.rate.mass)
  rw [NNReal.coe_mul, mul_pow] at h
  rw [perturb, profit_normalized, ← neg_sub (failure (addLaw A.rate.normalize W)),
    mul_neg, mul_neg, ← mul_assoc, ← sub_eq_add_neg]
  exact h

theorem perturb_profit (W : ProbabilityMeasure ℝ) (A B : Packet) (t : ℝ≥0) :
    |profit (perturb W A t) B - profit W B| ≤
      2 * (t : ℝ) * A.rate.mass * B.rate.mass := by
  have h₁ := abs_le.mp (cloud_change W A.rate.normalize (t*A.rate.mass))
  have h₂ := abs_le.mp (cloud_change (addLaw B.rate.normalize W) A.rate.normalize (t*A.rate.mass))
  have hb : (0 : ℝ) ≤ B.rate.mass := by positivity
  rw [perturb, profit_normalized, profit_normalized, cloud_commute, ← mul_sub, abs_mul,
    abs_of_nonneg hb, mul_comm _ (B.rate.mass : ℝ)]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) hb
  rw [NNReal.coe_mul] at h₁ h₂
  constructor <;> linarith

end Packet

end

end LargeKT.Canonical

