module

public import LargeKT.HeatSets
public import LargeKT.BridgeInput

/-! The many-set Ehrhard–Borell inequality in the threshold formulation. -/

@[expose] public section

open Finset Filter Topology Set MeasureTheory ProbabilityTheory

namespace LargeKT

theorem ehrhard_borell {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ι : Type) :
    EhrhardBorell ι (stdGaussian E) normalCDF := by
  classical
  intro I w z A hw hsum hbal hA hz
  let μ := stdGaussian E
  let B := weightedSetSum I w A
  let C := toMeasurable μ B
  let R := (fun x : E => -x) ⁻¹' Cᶜ
  let a := ∑ i ∈ I, w i * z i
  have hc : MeasurableSet C := measurableSet_toMeasurable ..
  have hr : MeasurableSet R := hc.compl.preimage (by fun_prop)
  have he : μ.real R = 1 - μ.real B := by
    have hm : μ.map (fun x => -x) Cᶜ = μ R := Measure.map_apply (by fun_prop) hc.compl
    rw [show μ.map (fun x => -x) = μ from gaussian_symmetric] at hm
    have hreal : μ.real R = μ.real Cᶜ := by rw [measureReal_def, measureReal_def, hm]
    rw [hreal, measureReal_compl hc, probReal_univ, measureReal_def, measureReal_def,
      show μ C = μ B from measure_toMeasurable _]
  by_contra! h
  have h' : μ.real B < normalCDF a := h
  have hlo : normalCDF (-a) < μ.real R := by rw [normalCDF_neg, he]; linarith
  have hpos : ∀ᶠ x in 𝓝[>] (-a), normalCDF x < μ.real R :=
    (normalCDF_continuous.continuousWithinAt.tendsto (s := Ioi (-a))).eventually_lt_const hlo
  have hgt : ∀ᶠ x in 𝓝[>] (-a), -a < x := self_mem_nhdsWithin
  obtain ⟨u, hu, hu'⟩ := (hgt.and hpos).exists
  change -a < u at hu
  let weights : Option I → ℝ := fun i => i.elim 1 (fun j => w j.val)
  let level : Option I → ℝ := fun i => i.elim u (fun j => z j.val)
  let events : Option I → Set E := fun i => i.elim R (fun j => A j.val)
  have hwt : ∀ i, 0 < weights i := by
    rintro (_ | i)
    · exact one_pos
    · exact hw _ i.property
  have hwSum : ∑ i, weights i = 1 + ∑ j ∈ I, w j := by
    rw [Fintype.sum_option]
    exact congrArg (1 + ·) (sum_coe_sort I w)
  have hwBal : ∀ i, 2 * weights i ≤ ∑ j, weights j := by
    rw [hwSum]
    rintro (_ | i)
    · change 2 * (1 : ℝ) ≤ _
      linarith
    · exact hbal _ i.property
  have hm : ∀ i, MeasurableSet (events i) := by
    rintro (_ | i)
    · exact hr
    · exact hA _ i.property
  have hlevel : ∀ i, normalCDF (level i) ≤ μ.real (events i) := by
    rintro (_ | i)
    · exact hu'.le
    · exact hz _ i.property
  have hstrict : 0 < ∑ i, weights i * level i := by
    rw [Fintype.sum_option]
    change 0 < 1 * u + ∑ i : I, w i.val * z i.val
    rw [sum_coe_sort I (fun i => w i * z i)]
    exact by change 0 < 1 * u + a; linarith
  obtain ⟨x, hx, hzero⟩ := Heat.zero_selection hwt hwBal hm hlevel hstrict
  rw [Fintype.sum_option] at hzero
  change (1 : ℝ) • x none + ∑ i : I, w i.val • x (some i) = 0 at hzero
  rw [one_smul] at hzero
  let y : ι → E := fun i => if h : i ∈ I then x (some ⟨i, h⟩) else 0
  have hy (i : I) : y i.val = x (some i) := by simp [y, i.property]
  have hmem : -x none ∈ B := by
    refine ⟨y, ?_, ?_⟩
    · exact fun i hi => (hy ⟨i, hi⟩).symm ▸ hx (some ⟨i, hi⟩)
    · rw [← sum_coe_sort I (fun i => w i • y i)]
      simp_rw [hy]
      rw [add_comm] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
  exact (show -x none ∉ C from hx none) (subset_toMeasurable μ B hmem)

theorem gaussian_sum_inequality : GaussianSumInequality :=
  fun _ t => ehrhard_borell (Fin t)

end LargeKT
