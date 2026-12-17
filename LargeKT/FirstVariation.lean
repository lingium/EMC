module

public import LargeKT.Packets

/-! First variation at a constrained minimum, with finite compensated jump packets. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

def Removable (η S : EnergyMeasure) : Prop :=
  ∃ C : ℝ≥0, ∀ A, MeasurableSet A → S A ≤ C * η A

variable {η S T : EnergyMeasure}

theorem Removable.zero (η : EnergyMeasure) : Removable η 0 :=
  ⟨0, fun A _ => by simp⟩

theorem Removable.add (h : Removable η S) (h' : Removable η T) : Removable η (S+T) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := h'
  exact ⟨c+d, fun A ha => by rw [add_apply, add_mul]; exact add_le_add (hc _ ha) (hd _ ha)⟩

theorem Removable.mul (h : Removable η S) (d : ℝ≥0) : Removable η (d • S) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨d*c, fun A ha => by
    rw [smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc _ ha) zero_le⟩

private theorem can_subtract (h : Removable η S) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (↑(t.toNNReal • S) : Measure Coord) ≤ (η : Measure Coord) := by
  obtain ⟨C,hC⟩ := h
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (C : ℝ) < 1 := by
    have hh : Continuous (fun x : ℝ => x * (C : ℝ)) := by fun_prop
    exact (hh.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simp : (0 : ℝ) * C < 1))
  filter_upwards [hs, self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  have hh : t.toNNReal * C ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ ht0.le, NNReal.coe_one]
    exact ht.le
  apply Measure.le_iff.mpr
  intro A hA
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_le_coe, smul_apply, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (hC A hA) zero_le).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left zero_le hh

open Packet

private theorem estimate_move (W : ProbabilityMeasure ℝ) (A B : Packet) (t : ℝ≥0)
    (h : failure (perturb W B t) ≤ failure (perturb W A t)) :
    (t : ℝ) * (profit (perturb W B t) A - profit (perturb W B t) B) ≤
      (t : ℝ)^2 * ((A.rate.mass : ℝ)^2 + 3*(B.rate.mass : ℝ)^2 +
        2*(B.rate.mass : ℝ)*A.rate.mass) := by
  have ht : (0 : ℝ) ≤ t := by positivity
  have hA := (abs_le.mp (perturb_error W A t)).2
  have hB := (abs_le.mp (perturb_error W B t)).1
  have hA' := mul_le_mul_of_nonneg_left (abs_le.mp (perturb_profit W B A t)).2 ht
  have hB' := mul_le_mul_of_nonneg_left (abs_le.mp (perturb_profit W B B t)).1 ht
  linarith only [h,hA,hB,hA',hB']

theorem compare_packets (m : Minimizer) (A B : Packet) (hB : Removable m.η B.part)
    (heq : A.shift = B.shift) : profit m.P A ≤ profit m.P B := by
  let C := (A.rate.mass : ℝ)^2 + 3*(B.rate.mass : ℝ)^2 + 2*(B.rate.mass : ℝ)*A.rate.mass
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, profit m.P A - profit m.P B ≤ t*C := by
    filter_upwards [can_subtract hB, self_mem_nhdsWithin] with t ht ht'
    have hp : 0 < t := ht'
    let ν : EnergyMeasure := ⟨(m.η : Measure Coord) - (↑(t.toNNReal • B.part) : Measure Coord),
      isFiniteMeasure_of_le _ Measure.sub_le⟩
    have hsum : ν + t.toNNReal • B.part = m.η :=
      FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le ht)
    have hs : Supported ν 1 := m.support.filter_mono (ae_mono Measure.sub_le)
    obtain ⟨X,hX⟩ := law_exists ν 1
    let W := X.map (fun x => x + -(t.toNNReal : ℝ) * B.shift)
    have hP : perturb W B t.toNNReal = m.P := by
      have hl := perturb_law hX B t.toNNReal
      rw [hsum] at hl
      exact law_unique hl m.law
    have hA : Law (ν + t.toNNReal • A.part) 1 (perturb W A t.toNNReal) := by
      have hl := perturb_law hX A t.toNNReal
      rw [heq] at hl
      exact hl
    have hmin := m.minimum _ _ (hs.add (A.support.mul _)) hA
    have h := estimate_move W A B t.toNNReal (by rwa [hP])
    rw [hP, Real.coe_toNNReal _ hp.le, sq, mul_assoc] at h
    exact le_of_mul_le_mul_left h hp
  have ht : Tendsto (fun t : ℝ => t*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_id.mul_const C).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  exact sub_nonpos.mp (ge_of_tendsto ht hsmall)


private theorem positive_gain (m : Minimizer) : ∃ x > 0, 0 < gain m.P x := by
  by_contra! h
  have hz (n : ℕ) : (m.P : Measure ℝ) (Set.Iio 0 \ Set.Iio (-((n:ℝ)+1))) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    apply le_antisymm _ measureReal_nonneg
    rw [measureReal_sdiff (Set.Iio_subset_Iio (by linarith [Nat.cast_nonneg (α := ℝ) n])) measurableSet_Iio]
    exact h _ (by positivity)
  have he : (⋃ n : ℕ, Set.Iio 0 \ Set.Iio (-((n:ℝ)+1))) = Set.Iio (0:ℝ) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact hn.1
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (-x)
      exact Set.mem_iUnion.mpr ⟨n,hx,fun hh => by rw [Set.mem_Iio] at hh; linarith⟩
  have hh := measure_iUnion_null hz
  rw [he] at hh
  have hp := m.lower
  rw [failure, Measure.real, hh, ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

private theorem ratio_comparison (m : Minimizer) (A B C D : Packet)
    (hB : Removable m.η B.part) (hD : Removable m.η D.part)
    (hab : B.shift < A.shift) (hcd : C.shift < D.shift) :
    (profit m.P A - profit m.P B) / (A.shift - B.shift) ≤
      (profit m.P D - profit m.P C) / (D.shift - C.shift) := by
  let t := (A.shift - B.shift).toNNReal
  let u := (D.shift - C.shift).toNNReal
  have ht : (t : ℝ) = A.shift - B.shift := Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)
  have hu : (u : ℝ) = D.shift - C.shift := Real.coe_toNNReal _ (sub_nonneg.mpr hcd.le)
  have hm : (combine (mul u A) (mul t C)).shift = (combine (mul u B) (mul t D)).shift := by
    change (u:ℝ)*A.shift + t*C.shift = (u:ℝ)*B.shift + t*D.shift
    rw [hu,ht]
    ring
  have hh := compare_packets m _ _ ((hB.mul u).add (hD.mul t)) hm
  simp only [profit_combine, profit_mul, ht, hu] at hh
  rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hcd)]
  linarith only [hh]

/-- A supporting price for the first moment. The same slope works for additions,
    deletions, and combinations on either side of the origin. -/
theorem contact_price (m : Minimizer) :
    ∃ d : ℝ, 0 < d ∧ (∀ A : Packet, profit m.P A ≤ d*A.shift) ∧
      ∀ A : Packet, Removable m.η A.part → profit m.P A = d*A.shift := by
  let S : Set ℝ := {x | ∃ A B : Packet, Removable m.η B.part ∧ B.shift < A.shift ∧
    (profit m.P A - profit m.P B) / (A.shift - B.shift) = x}
  obtain ⟨x,hx,hg⟩ := positive_gain m
  let R := point x (by linarith)
  have hmem : gain m.P x / x ∈ S := by
    refine ⟨R, zero, Removable.zero _, hx, ?_⟩
    simp [R,point,zero,profit]
  have hne : S.Nonempty := ⟨_,hmem⟩
  have hbound (C D : Packet) (hd : Removable m.η D.part) (hcd : C.shift < D.shift) :
      (profit m.P D - profit m.P C) / (D.shift - C.shift) ∈ upperBounds S := by
    rintro _ ⟨A,B,hb,hab,rfl⟩
    exact ratio_comparison m A B C D hb hd hab hcd
  have hb : BddAbove S := ⟨_,hbound (point (-1) le_rfl) zero (Removable.zero _) (by
    change (-1:ℝ) < 0; norm_num)⟩
  let d := sSup S
  have hcomp (A B : Packet) (hB : Removable m.η B.part) :
      profit m.P A - profit m.P B ≤ d*(A.shift-B.shift) := by
    rcases lt_trichotomy A.shift B.shift with h | h | h
    · have hu : d ≤ (profit m.P B - profit m.P A) / (B.shift - A.shift) :=
        csSup_le hne (hbound A B hB h)
      linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hu]
    · rw [h,sub_self,mul_zero]
      exact sub_nonpos.mpr (compare_packets m A B hB h)
    · exact (div_le_iff₀ (sub_pos.mpr h)).mp (le_csSup hb ⟨A,B,hB,h,rfl⟩)
  have hupper (A : Packet) : profit m.P A ≤ d*A.shift := by
    have hh := hcomp A zero (Removable.zero _)
    rw [profit_zero, sub_zero, show zero.shift = 0 from rfl, sub_zero] at hh
    exact hh
  refine ⟨d, (div_pos hg hx).trans_le (le_csSup hb hmem), hupper, ?_⟩
  intro A hA
  have hh := hcomp zero A hA
  rw [profit_zero, show zero.shift = 0 from rfl] at hh
  exact le_antisymm (hupper A) (by linarith)

end

end LargeKT.Canonical

