module

public import LargeKT.UnitHorizon
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Binomial approximation to the finite compensated jump laws. -/

@[expose] public section

open Filter Topology Finset MeasureTheory
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

namespace Trial

def fourier (W : Trial) (u : ℝ) :=
  ∑ i, (W.p i : ℂ) * Complex.exp (-(W.x i : ℂ) * u * Complex.I)

def law (W : Trial) : ProbabilityMeasure ℝ :=
  ⟨∑ i, ENNReal.ofReal (W.p i) • Measure.dirac (-(W.x i)), by
    constructor
    rw [_root_.sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => W.nonneg i), W.total, ENNReal.ofReal_one]⟩

theorem fourier_law (W : Trial) (u : ℝ) :
    charFun (W.law : Measure ℝ) u = W.fourier u := by
  unfold law fourier
  rw [charFun_apply, ProbabilityMeasure.coe_mk, integral_finsetSum_measure]
  · refine sum_congr rfl ?_
    intro i _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (W.nonneg _),
      Complex.real_smul, Real.inner_apply]
    push_cast
    rfl
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem event_le_closed (W : Trial) (V ε : ℝ) :
    W.event V ε ≤ (W.law : Measure ℝ).real (Set.Iic (1-V-ε)) := by
  unfold event mean law
  rw [Measure.real, ProbabilityMeasure.coe_mk, _root_.sum_apply, ENNReal.toReal_sum]
  · refine sum_le_sum ?_
    intro i _
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (W.nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (W.nonneg _)
    dsimp only [hit]
    split
    · rename_i hx
      rw [Measure.dirac_apply_of_mem (show -W.x i ∈ Set.Iic (1-V-ε) from
        Set.mem_Iic.mpr (by linarith)), ENNReal.toReal_one]
    · exact ENNReal.toReal_nonneg
  · intro i _
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

private def factor (u p t : ℝ) : ℂ :=
  Complex.exp (-(p : ℂ)*u*t*Complex.I) *
    (1 + (p : ℂ)*(Complex.exp ((u : ℂ)*t*Complex.I)-1))

private theorem fourier_add (W : Trial) {u p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) :
    (W.add u p hp hp').fourier t = W.fourier t * factor u p t := by
  change (∑ i : W.ι ⊕ W.ι, ((W.add u p hp hp').p i : ℂ) *
    Complex.exp (-((W.add u p hp hp').x i : ℂ) * t * Complex.I)) = _
  rw [Fintype.sum_sum_type, ← sum_add_distrib, fourier, sum_mul]
  refine sum_congr rfl ?_
  intro i _
  simp only [add, Sum.elim_inl, Sum.elim_inr, factor]
  push_cast
  rw [show -((W.x i : ℂ) + p*u-u)*t*Complex.I =
      -((W.x i : ℂ)+p*u)*t*Complex.I + (u:ℂ)*t*Complex.I by ring,
    Complex.exp_add, show -((W.x i : ℂ)+p*u)*t*Complex.I =
      -(W.x i : ℂ)*t*Complex.I + -(p : ℂ)*u*t*Complex.I by ring, Complex.exp_add]
  ring

private theorem add_trials {W : Trial} {V D δ u p : ℝ} (hW : W.Good V D δ)
    (hu : 0 < u) (hp : 0 ≤ p) (hp' : p ≤ 1/2) (n : ℕ) :
    ∃ Y : Trial, Y.Good (V + n * (p*u^2)) (D + n * (p*u^2*(1-u))) (δ+n*(2*p^2)) ∧
      ∀ t, Y.fourier t = W.fourier t * factor u p t ^ n := by
  induction n with
  | zero => exact ⟨W, by simpa, fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨Y,hY,he⟩ := ih
    refine ⟨Y.add u p hp (by linarith), ?_, ?_⟩
    · simp only [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact hY.step hu hp hp'
    · intro t
      rw [fourier_add, he, pow_succ, mul_assoc]

def binomialFactor (x l t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(l : ℂ)*x*t*Complex.I) *
    (1 + ((l : ℂ)*(Complex.exp ((x : ℂ)*t*Complex.I)-1))/n)^n

theorem tendsto_factor (x l t : ℝ) :
    Tendsto (binomialFactor x l t) atTop (𝓝 (Complex.exp ((l : ℂ)*raw t x))) := by
  have h := (Complex.tendsto_one_add_div_pow_exp
    ((l : ℂ)*(Complex.exp ((x : ℂ)*t*Complex.I)-1))).const_mul
    (Complex.exp (-(l : ℂ)*x*t*Complex.I))
  rw [← Complex.exp_add] at h
  have he : (l : ℂ)*raw t x = -(l : ℂ)*x*t*Complex.I +
      (l : ℂ)*(Complex.exp ((x : ℂ)*t*Complex.I)-1) := by unfold raw; ring
  rw [he]
  exact h

theorem add_binomial {W : Trial} {V D δ x l : ℝ} (hW : W.Good V D δ)
    (hx : 0 < x) (hl : 0 ≤ l) {n : ℕ} (hn : 0 < n) (hsmall : l / n ≤ 1/2) :
    ∃ Y : Trial, Y.Good (V + l*x^2) (D + l*x^2*(1-x)) (δ + 2*l^2/n) ∧
      ∀ t, Y.fourier t = W.fourier t * binomialFactor x l t n := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨Y,hY,he⟩ := add_trials hW hx (div_nonneg hl hp.le) hsmall n
  have h1 : (n : ℝ) * (l / n * x ^ 2) = l*x^2 := by field_simp
  have h2 : (n : ℝ) * (l / n * x ^ 2 * (1-x)) = l*x^2*(1-x) := by field_simp
  have h3 : (n : ℝ) * (2*(l/n)^2) = 2*l^2/n := by field_simp
  rw [h1,h2,h3] at hY
  refine ⟨Y,hY,fun t => ?_⟩
  rw [he, factor, mul_pow, ← Complex.exp_nat_mul, binomialFactor]
  have hp' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  congr 3 <;> field_simp


variable {I : Type*}

private theorem finite_trials (S : Finset I) (x l : I → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hl : ∀ i ∈ S, 0 ≤ l i)
    {n : ℕ} (hn : 0 < n) (hp : ∀ i ∈ S, l i / n ≤ 1 / 2) :
    ∃ W : Trial, W.Good (∑ i ∈ S, l i * x i ^ 2) (∑ i ∈ S, l i * x i ^ 2 * (1-x i))
        ((∑ i ∈ S, 2 * l i ^ 2) / n) ∧
      ∀ t, W.fourier t = ∏ i ∈ S, binomialFactor (x i) (l i) t n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨zero, by simpa using good_zero, fun t => ?_⟩
    change (∑ _i : Unit, (↑(1:ℝ) : ℂ) * Complex.exp (-↑(0:ℝ) * t * Complex.I)) = _
    simp
  | insert i S hi ih =>
    obtain ⟨W,hW,hf⟩ := ih (fun j hj => hx _ (mem_insert_of_mem hj))
      (fun j hj => hl _ (mem_insert_of_mem hj)) (fun j hj => hp _ (mem_insert_of_mem hj))
    obtain ⟨Y,hY,hy⟩ := add_binomial hW (hx i (mem_insert_self ..)) (hl i (mem_insert_self ..)) hn
      (hp i (mem_insert_self ..))
    refine ⟨Y,?_,fun t => ?_⟩
    · rw [sum_insert hi, sum_insert hi, sum_insert hi, add_div, add_comm (l i * x i ^ 2),
        add_comm (l i * x i ^ 2 * (1-x i)), add_comm (2*l i ^ 2 / n)]
      exact hY
    · rw [hy, hf, prod_insert hi, mul_comm]

/-- For any fixed finite family of jump types, binomial approximants satisfy the
    threshold inequalities with an error tending to zero. -/
theorem approximate_finite (S : Finset I) (x l : I → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) (hl : ∀ i ∈ S, 0 ≤ l i) :
    ∃ (W : ℕ → Trial) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      (∀ j, (W j).Good (∑ i ∈ S, l i*x i^2) (∑ i ∈ S, l i*x i^2*(1-x i)) (δ j)) ∧
      ∀ t : ℝ, Tendsto (fun j => (W j).fourier t) atTop
        (𝓝 (Complex.exp (∑ i ∈ S, (l i : ℂ)*raw t (x i)))) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, l i / n ≤ 1 / 2 := by
    apply (eventually_all_finset S).mpr
    intro i _
    have ht : Tendsto (fun n : ℕ => l i / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).mono fun _ h => h.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hsmall.and (eventually_gt_atTop 0))
  let p := fun j => j + N
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right j N) tendsto_id
  choose W hW hf using fun j =>
    finite_trials S x l hx hl (hN (p j) (Nat.le_add_left ..)).2 (hN (p j) (Nat.le_add_left ..)).1
  refine ⟨W, fun j => (∑ i ∈ S, 2 * l i ^ 2) / p j,
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp), hW, ?_⟩
  intro t
  simp only [hf, Complex.exp_sum]
  exact (tendsto_finsetProd S (fun i _ => tendsto_factor (x i) (l i) t)).comp hp

end Trial

end

end LargeKT.Canonical

