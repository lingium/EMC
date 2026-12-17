module

public import LargeKT.UnitBernoulli

/-!
# Transfer across weak limits

The cutoff is kept strictly positive while passing to the limit on a closed half-line.
Only after this step is the cutoff removed.
-/

@[expose] public section

open Filter Topology MeasureTheory Real Finset
open scoped ENNReal

namespace LargeKT.Canonical

noncomputable section

theorem closed_bound_transfer {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    {S : Set ℝ} {g h : ℕ → ℝ} {x y : ℝ} (hs : IsClosed S)
    (hP : Tendsto P atTop (𝓝 Q)) (hg : Tendsto g atTop (𝓝 x)) (hh : Tendsto h atTop (𝓝 y))
    (hn : ∀ n, 0 ≤ h n) (hb : ∀ n, g n ≤ (P n : Measure ℝ).real S * h n) :
    x ≤ (Q : Measure ℝ).real S * y := by
  let m := (Q : Measure ℝ).real S
  have hd := ((continuous_id.mul_const y).continuousWithinAt
    (x := m) (s := Set.Ioi m))
  apply ge_of_tendsto (show Tendsto (fun b => b*y) (𝓝[>] m) (𝓝 (m*y)) from hd)
  filter_upwards [self_mem_nhdsWithin] with b hmb
  have hmass : (Q : Measure ℝ) S < ENNReal.ofReal b :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hmb
  have hu := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP hs).trans_lt hmass
  refine le_of_tendsto_of_tendsto hg (hh.const_mul b) ?_
  filter_upwards [eventually_lt_of_limsup_lt hu] with n hnb
  have hlt := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hnb
  exact (hb n).trans (mul_le_mul_of_nonneg_right hlt.le (hn n))

def Horizon (P : ProbabilityMeasure ℝ) (V D δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ L ≥ 2, Real.exp (-δ-L*ε) - Real.exp (1-L) ≤
    (P : Measure ℝ).real (Set.Iic (1-V-ε)) * (Real.exp V + ε*L - varianceGap V D)

theorem horizon_limit {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    {V : ℝ} {D δ : ℕ → ℝ} {d : ℝ}
    (hV : 0 ≤ V) (hP : Tendsto P atTop (𝓝 Q))
    (hD : Tendsto D atTop (𝓝 d)) (hδ : Tendsto δ atTop (𝓝 0))
    (hh : ∀ j, Horizon (P j) V (D j) (δ j)) : Horizon Q V d 0 := by
  intro ε hε L hL
  have hg : Tendsto (fun j => varianceGap V (D j)) atTop (𝓝 (varianceGap V d)) :=
    ((tendsto_const_nhds (x := (1:ℝ))).sub ((hD.mul_const (unitDeficit 1)).neg.rexp)).const_mul _
  exact closed_bound_transfer isClosed_Iic hP ((hδ.neg.sub_const (L*ε)).rexp.sub_const _)
    (tendsto_const_nhds.sub hg) (fun _ => horizon_factor_nonnegative hV hε.le hL)
    (fun j => hh j ε hε L hL)

theorem horizon_strict {Q : ProbabilityMeasure ℝ} {V D : ℝ}
    (hV : 0 ≤ V) (hh : Horizon Q V D 0) :
    1 ≤ (Q : Measure ℝ).real (Set.Iio (1-V)) * (Real.exp V - varianceGap V D) := by
  let F := (Q : Measure ℝ).real (Set.Iio (1-V))
  have hmid (L : ℝ) (hL : 2 ≤ L) : 1 - Real.exp (1-L) ≤ F * (Real.exp V - varianceGap V D) := by
    let g := fun ε => Real.exp (-(0:ℝ)-L*ε) - Real.exp (1-L)
    let f := fun ε => F * (Real.exp V + ε*L - varianceGap V D)
    have hg : Continuous g := by unfold g; fun_prop
    have hf : Continuous f := by unfold f; fun_prop
    have h0 : g 0 ≤ f 0 := by
      refine le_of_tendsto_of_tendsto (hg.continuousWithinAt (s := Set.Ioi 0))
        (hf.continuousWithinAt (s := Set.Ioi 0)) ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have he : 0 < ε := hε
      exact (hh ε he L hL).trans (mul_le_mul_of_nonneg_right
        (measureReal_mono (Set.Iic_subset_Iio.mpr (sub_lt_self _ he)))
        (horizon_factor_nonnegative hV he.le hL))
    simpa only [g, f, zero_mul, mul_zero, neg_zero, sub_zero, Real.exp_zero, add_zero] using h0
  have hl : Tendsto (fun L : ℝ => 1 - Real.exp (1-L)) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg, Real.exp_add, mul_zero, sub_zero, neg_zero, add_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp 1)))
  exact le_of_tendsto hl ((eventually_ge_atTop _).mono hmid)

theorem finite_horizon {I : Type*} (S : Finset I) (x l : I → ℝ) {P : ProbabilityMeasure ℝ}
    (hx : ∀ i ∈ S, 0 < x i ∧ x i ≤ 1) (hl : ∀ i ∈ S, 0 ≤ l i)
    (hV : ∑ i ∈ S, l i * x i ^ 2 ≤ 1)
    (hcf : ∀ u, charFun (P : Measure ℝ) u = Complex.exp (∑ i ∈ S, (l i : ℂ)*raw u (x i))) :
    Horizon P (∑ i ∈ S, l i * x i ^ 2) (∑ i ∈ S, l i * x i ^ 2 * (1-x i)) 0 := by
  obtain ⟨W,δ,hδ,hW,hf⟩ := Trial.approximate_finite S x l (fun i hi => (hx i hi).1) hl
  have h0 : 0 ≤ ∑ i ∈ S, l i * x i ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (hl i hi) (sq_nonneg _)
  have hD : 0 ≤ ∑ i ∈ S, l i * x i ^ 2 * (1-x i) :=
    sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hl i hi) (sq_nonneg _)) (sub_nonneg.mpr (hx i hi).2)
  have hlim : Tendsto (fun j => (W j).law) atTop (𝓝 P) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro u
    simp only [Trial.fourier_law, hcf]
    exact hf u
  refine horizon_limit h0 hlim tendsto_const_nhds hδ ?_
  intro j ε hε L hL
  exact ((hW j).horizon h0 hV hD hε.le hL).trans
    (mul_le_mul_of_nonneg_right ((W j).event_le_closed _ _)
      (horizon_factor_nonnegative h0 hε.le hL))

end

end LargeKT.Canonical

