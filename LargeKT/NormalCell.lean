module

public import LargeKT.BinomialLog
public import LargeKT.HeatFlow

/-! Integer rounding cells for one increment of the Gaussian process. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

namespace LargeKT.Bridge

noncomputable section

def binWeight (n : ℕ) (p : ℝ) (c : ℕ) :=
  (n.choose c : ℝ) * p^c * (1-p)^(n-c)

def cell (n : ℕ) (p : ℝ) (c : ℕ) : Set ℝ :=
  (fun x : ℝ => Real.sqrt (n*p*(1-p)) * x) ⁻¹' Ico (c - n*p) ((c:ℝ)+1 - n*p)

theorem measurable_cell (n : ℕ) (p : ℝ) (c : ℕ) : MeasurableSet (cell n p c) :=
  measurableSet_Ico.preimage (by fun_prop)

theorem cell_error {n c : ℕ} {p z : ℝ} (h : z ∈ cell n p c) :
    |((c:ℝ) - n*p) - Real.sqrt (n*p*(1-p)) * z| ≤ 1 := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]
  constructor <;> linarith

theorem disjoint_cells (n : ℕ) (p : ℝ) : Pairwise (fun i j => Disjoint (cell n p i) (cell n p j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨hi, hi'⟩ ⟨hj, hj'⟩
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℝ)+1 ≤ j := by exact_mod_cast h
    linarith
  · have h' : (j : ℝ)+1 ≤ i := by exact_mod_cast h
    linarith

theorem cell_lower {n c : ℕ} {p W : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (hw : 1 ≤ W)
    (hm : 2*W ≤ n*p) (hc : |(c:ℝ) - n*p| ≤ W) :
    (1 - localError (n*p) W) * binWeight n p c ≤ Heat.γ.real (cell n p c) := by
  let v := (n:ℝ)*p*(1-p)
  let I := Ico ((c:ℝ) - n*p) ((c:ℝ) + 1 - n*p)
  have hv : 0 < v := mul_pos (by linarith) (by linarith)
  have hv' : NNReal.mk v hv.le ≠ 0 := by
    exact ne_of_gt (show (0 : NNReal) < NNReal.mk v hv.le from hv)
  let μ := gaussianReal 0 (NNReal.mk v hv.le)
  have he : Heat.γ.map (fun x => Real.sqrt v * x) = μ := by
    rw [Heat.γ, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hv.le]
  have heq : Heat.γ.real (cell n p c) = ∫ z in I, gaussianPDFReal 0 (NNReal.mk v hv.le) z := by
    rw [measureReal_def, show Heat.γ (cell n p c) = μ I from
      (Measure.map_apply (by fun_prop : Measurable (fun x => Real.sqrt v * x)) measurableSet_Ico
        (μ := Heat.γ)).symm.trans (congrArg (fun ν : Measure ℝ => ν I) he)]
    rw [show μ = _ from rfl, gaussianReal_apply_eq_integral _ hv', ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ico (fun z _ => gaussianPDFReal_nonneg ..))]
  rw [heq]
  have hpos : 0 ≤ binWeight n p c :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _))
      (pow_nonneg (by linarith) _)
  let B := (1-localError (n*p) W) * binWeight n p c
  have hi : B = ∫ _ : ℝ in I, B := by
    rw [setIntegral_const, smul_eq_mul, show volume.real I = 1 by
      rw [measureReal_def, Real.volume_Ico, show (c:ℝ) + 1 - n*p - (c - n*p) = 1 by ring]
      simp, one_mul]
  apply hi.le.trans
  apply setIntegral_mono_on (integrableOn_const (by exact measure_Ico_lt_top.ne))
    (integrable_gaussianPDFReal ..).integrableOn measurableSet_Ico
  intro z hz
  have hz' : |z - (c - n*p)| ≤ 1 := by
    obtain ⟨h1, h2⟩ := hz
    rw [abs_le]
    constructor <;> linarith
  have hpdf := gaussianPDFReal_pos 0 _ z hv'
  rcases hpos.eq_or_lt with hzero | hpos
  · unfold B
    rw [← hzero, mul_zero]
    exact hpdf.le
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 1 - localError (n*p) W ≤ exp (-localError (n*p) W) by
      linarith [Real.add_one_le_exp (-localError (n*p) W)]) hpos.le)
  apply (log_le_log_iff (mul_pos (exp_pos _) hpos) hpdf).mp
  rw [log_mul (exp_pos _).ne' hpos.ne', log_exp, gaussianPDFReal_def]
  simp only [NNReal.coe_mk, sub_zero]
  rw [log_mul (by positivity) (by positivity), log_inv, log_sqrt (by positivity),
    log_mul (by positivity : 2*π ≠ 0) hv.ne', log_exp]
  unfold v binWeight
  have hb := binomial_log hp hp' hw hm hc hz'
  simp only [neg_div] at hb ⊢
  linarith only [hb]

end

end LargeKT.Bridge
