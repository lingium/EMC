module

public import Common.Variance
public import Common.Star

/-! Simultaneous selection of good blocks without conditioning on a rare event.
An average square bound is applied separately at each stage. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q : Edge} {r s d : ℕ} {a : ℝ} {G Y Z : Family}

def density (Q : Edge) (r : ℕ) (G : Family) := mass (Q.powersetCard r) G

def deletionChange (Q : Edge) (r d : ℕ) (G : Family) (E : Edge) :=
  (d : ℝ) * (density (Q \ E) r G - density Q r G)

theorem mass_nonneg (A B : Family) : 0 ≤ mass A B :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem mass_le_one (A B : Family) : mass A B ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card (inter_subset_left ..))) (Nat.cast_nonneg _)

theorem low_cost {A : Family} (g : Edge → ℝ)
    (hg : ∀ E, 0 ≤ g E) (c : ℝ) (hc : av A g < c * mass A G) :
    ∃ E ∈ A ∩ G, g E < c := by
  by_contra! h
  apply hc.not_ge
  rw [← av_indicator, ← av_smul]
  apply av_mono
  intro E he
  by_cases h' : E ∈ G
  · simpa [h'] using h E (mem_inter.mpr ⟨he, h'⟩)
  · simpa [h'] using hg E

/-- Simultaneously control the supply of further good blocks and two densities
on the remaining vertices. The first loss is measured in units of 1/d. -/
theorem select_block (hr : 1 ≤ r) (hrs : r ≤ s) (hd : 1 ≤ d) (hsize : d * s ≤ #Q - s)
    (ha : 0 < a) (hα : 5000 * a^2 ≤ density Q r G) (Y Z : Family) :
    ∃ E ∈ Q.powersetCard r ∩ G,
      (d : ℝ) * (density Q r G - density (Q \ E) r G) ≤ 21 / 20 ∧
      a * d * (density (Q \ E) s Y - density Q s Y) ≤ 1 ∧
      a * d * (density (Q \ E) r Z - density Q r Z) ≤ 1 := by
  have hle := Nat.le_mul_of_pos_left s hd
  have hdr := (Nat.mul_le_mul_left d hrs).trans hsize
  have hds := hsize.trans (Nat.sub_le_sub_left hrs (#Q))
  have hdr' := (Nat.mul_le_mul_left d hrs).trans hds
  let A := Q.powersetCard r
  let D := deletionChange Q r d G
  let Y' := deletionChange Q s d Y
  let Z' := deletionChange Q r d Z
  let α := density Q r G
  have h₁ : sqMean A D ≤ α := by
    apply (disjoint_variance hr hr (by omega) hdr' hdr' G).trans
    change α * (1 - α) ≤ α
    nlinarith [sq_nonneg α]
  have h₂ : sqMean A Y' ≤ 1 := by
    apply (disjoint_variance hr (hr.trans hrs) (by omega) hds hdr Y).trans
    nlinarith [sq_nonneg (mass (Q.powersetCard s) Y - 1/2)]
  have h₃ : sqMean A Z' ≤ 1 := by
    apply (disjoint_variance hr hr (by omega) hdr' hdr' Z).trans
    nlinarith [sq_nonneg (mass A Z - 1/2)]
  let cost := fun E => (D E)^2 + 100 * a^2 * ((Y' E)^2 + (Z' E)^2)
  have hc : av A cost < 11 / 10 * α := by
    unfold cost
    rw [av_add, av_smul, av_add]
    change sqMean A D + 100 * a^2 * (sqMean A Y' + sqMean A Z') < 11 / 10 * α
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (sq_nonneg a)
    change 5000 * a^2 ≤ α at hα
    linarith [sq_pos_of_pos ha]
  obtain ⟨E, he, hcost⟩ := low_cost (A := A) (G := G) cost
    (fun E => by unfold cost; positivity) _ hc
  have hyy := mul_nonneg (sq_nonneg a) (sq_nonneg (Y' E))
  have hzz := mul_nonneg (sq_nonneg a) (sq_nonneg (Z' E))
  unfold cost at hcost
  have hD : -(21 / 20) ≤ D E := by nlinarith
  have hy : a * Y' E ≤ 1 := by nlinarith [sq_nonneg (D E), sq_nonneg (a * Y' E - 1)]
  have hz : a * Z' E ≤ 1 := by nlinarith [sq_nonneg (D E), sq_nonneg (a * Z' E - 1)]
  refine ⟨E, he, ?_, ?_, ?_⟩
  · dsimp only [D, deletionChange] at hD
    linarith
  · rwa [mul_assoc]
  · rwa [mul_assoc]

/-- Select q disjoint actual blocks while preserving the two monitored densities.
Only the first q - 1 choices have to leave another block available. -/
theorem select_blocks (q : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hd : 1 ≤ d)
    (hsize : d * s + s + (q - 1) * r ≤ #Q)
    (ha : 0 < a) (hα : 5000 * a^2 * d + (↑(q - 1 : ℕ) : ℝ) * (21 / 20) ≤
      d * density Q r G) (Y Z : Family) :
    ∃ U ⊆ Q, #U + q * r = #Q ∧
      a * d * (density U s Y - density Q s Y) ≤ q ∧
      a * d * (density U r Z - density Q r Z) ≤ q ∧
      ∃ A : Fin q → Edge, (∀ i, A i ∈ Q.powersetCard r ∩ G) ∧
        Pairwise (fun i j => Disjoint (A i) (A j)) ∧ ∀ i, Disjoint (A i) U := by
  induction q generalizing Q with
  | zero =>
    exact ⟨Q, Subset.refl _, by simp, by simp, by simp, Fin.elim0, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ q ih =>
    rw [Nat.add_sub_cancel] at hsize hα
    have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hG : 5000 * a^2 ≤ density Q r G := by
      apply (mul_le_mul_iff_left₀ hp).mp
      linarith [Nat.cast_nonneg (α := ℝ) q]
    obtain ⟨E, he, hg, hy, hz⟩ :=
      select_block hr hrs hd (by omega : d * s ≤ #Q - s) ha hG Y Z
    obtain ⟨hes, hec⟩ := mem_powersetCard.mp (mem_inter.mp he).1
    have hw := card_sdiff_add_card_eq_card hes
    rw [hec] at hw
    by_cases hq : q = 0
    · subst q
      refine ⟨Q \ E, sdiff_subset .., by simpa using hw, by simpa, by simpa,
        fun _ => E, fun _ => he, fun i j h => (h (by omega)).elim, ?_⟩
      exact fun _ => disjoint_right.mpr (fun _ h => (mem_sdiff.mp h).2)
    have hq' : q - 1 + 1 = q := by omega
    have hqr : (q - 1) * r + r = q * r := (Nat.succ_mul ..).symm.trans (by rw [Nat.succ_eq_add_one, hq'])
    have hc : (↑(q - 1 : ℕ) : ℝ) + 1 = q := by exact_mod_cast hq'
    obtain ⟨U, hu, hcard, huY, huZ, A, hA, hdis, hrem⟩ := ih
      (Q := Q \ E) (by omega) (by linarith)
    have hEA (i : Fin q) : Disjoint E (A i) := by
      have hs := (mem_powersetCard.mp (mem_inter.mp (hA i)).1).1
      exact disjoint_right.mpr (fun _ h => (mem_sdiff.mp (hs h)).2)
    refine ⟨U, hu.trans (sdiff_subset ..), by rw [Nat.succ_mul]; omega,
      by rw [Nat.cast_succ]; linarith, by rw [Nat.cast_succ]; linarith,
      Fin.cons (α := fun _ => Edge) E A, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact he
      | succ i =>
        obtain ⟨h1, h2⟩ := mem_inter.mp (hA i)
        exact mem_inter.mpr ⟨powersetCard_mono (sdiff_subset ..) h1, h2⟩
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (h rfl).elim
      · exact hEA _
      · exact (hEA _).symm
      · exact hdis (fun he => h (congrArg Fin.succ he))
    · intro i
      cases i using Fin.cases with
      | zero => exact disjoint_right.mpr (fun _ h => (mem_sdiff.mp (hu h)).2)
      | succ i => exact hrem i

end

end LargeKT
