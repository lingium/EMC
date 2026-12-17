module

public import FixK.Weights
public import FixK.System
public import Common.LinearProjection

/-! Sorted weights yield a common initial segment. Threshold deficits are
charged to the exceptional mass of their own color. -/

@[expose] public section

open Finset LargeKT SharpTailMatching.Matching

namespace FixK

noncomputable section

def step (a : ℝ) (m i : ℕ) := if i < m then a else 0

theorem step_distance {n m : ℕ} (hm : m ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (w : ℕ → ℝ) (hs : Antitone w) (hw : ∀ v, 0 ≤ w v) :
    ∑ v ∈ range n, |w v - step a m v| ≤
      2 * (∑ v ∈ range n, twoAtomCost a (w v)) + |(∑ v ∈ range n, w v) - a*m| := by
  let r := fun v => if a/2 ≤ w v then a else 0
  let u := step a m
  have hr (v) : |w v - r v| = twoAtomCost a (w v) :=
    (twoAtomCost_eq_rounding_error ha (hw v)).symm
  have hu : (∑ v ∈ range n, u v) = a*m := by
    have he : (range n).filter (fun v => v < m) = range m := by
      ext v
      simp only [mem_filter, mem_range]
      omega
    simp only [u, step, ← sum_filter, he, sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hord : (∀ i, u i ≤ r i) ∨ (∀ i, r i ≤ u i) := by
    by_cases h : a/2 ≤ w m
    · left
      intro i
      by_cases hi : i < m
      · simp [u, step, hi, h.trans (hs hi.le), r]
      · simp only [u, step, ite_eq_right hi, r]; split <;> simp [ha]
    · right
      intro i
      by_cases hi : i < m
      · simp only [u, step, ite_eq_left hi, r]; split <;> simp [ha]
      · have hl := (hs (le_of_not_gt hi)).trans_lt (lt_of_not_ge h)
        simp [u, step, hi, r, hl.not_ge]
  have heq : ∑ v ∈ range n, |r v - u v| = |(∑ v ∈ range n, r v) - a*m| := by
    rw [← hu, ← sum_sub_distrib]
    rcases hord with hh | hh
    · rw [abs_of_nonneg (sum_nonneg (fun v _ => sub_nonneg.mpr (hh v)))]
      exact sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.mpr (hh i))
    · rw [abs_of_nonpos (sum_nonpos (fun v _ => sub_nonpos.mpr (hh v))), ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => abs_of_nonpos (sub_nonpos.mpr (hh i))
  have hdiff := abs_sum_le_sum_abs (s := range n) (f := fun v => w v - r v)
  simp only [sum_sub_distrib, hr] at hdiff
  have hle := sum_le_sum (s := range n) (fun v _ => abs_sub_le (w v) (r v) (u v))
  simp only [sum_add_distrib, hr, heq] at hle
  apply hle.trans
  linarith [abs_sub_le (∑ v ∈ range n, r v) (∑ v ∈ range n, w v) (a*m),
    abs_sub_comm (∑ v ∈ range n, r v) (∑ v ∈ range n, w v)]

variable {n k t : ℕ} {F : Fin t → Family} {δ : ℝ}

theorem outside_mass (c : Cover n k F δ) (hk : 2 ≤ k) (hn : k ≤ n)
    (i : Fin t) (U : Family) (hu : U ⊆ F i) (u : ℕ → ℝ)
    (hbad : ∀ E ∈ U, ∑ v ∈ E, u v ≤ 1 - (k : ℝ)⁻¹) :
    mass (slice n k) U ≤ k * (1 - c.a i + (k : ℝ)/n * ∑ v ∈ range n, |c.w v - u v|) := by
  let f := fun v => |c.w v - u v|
  have hnr : k ≤ #(range n) := by rwa [card_range]
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hle : av (slice n k) (fun E => (k : ℝ)⁻¹ * (if E ∈ U then 1 else 0)) ≤
      av (slice n k) (fun E => (1 - c.a i) + ∑ v ∈ E, f v) := by
    apply av_mono
    intro E _
    split
    · rename_i he
      have h := sum_le_sum (s := E) (fun v _ => le_abs_self (c.w v - u v))
      rw [sum_sub_distrib] at h
      unfold f
      linarith [hbad E he, c.edge i E (hu he)]
    · rw [mul_zero]
      exact add_nonneg (sub_nonneg.mpr (c.threshold_le i)) (sum_nonneg fun _ _ => abs_nonneg _)
  rw [av_smul, av_indicator, av_add, LargeKT.slice, av_const (slice_nonempty hnr),
    linear_form_mean (by omega) hnr, card_range] at hle
  exact (inv_mul_le_iff₀ hp).mp hle

private theorem step_sum (E : Edge) (a : ℝ) (m : ℕ) :
    ∑ v ∈ E, step a m v = #(E ∩ range m) * a := by
  have he : E.filter (fun v => v < m) = E ∩ range m := by ext; simp
  simp only [step, ← sum_filter, he, sum_const, nsmul_eq_mul]

theorem clique_mass (c : Cover n k F δ) (hk : 2 ≤ k) (hn : k ≤ n)
    (hf : ∀ i, F i ⊆ slice n k) (m : ℕ) (i : Fin t) :
    mass (slice n k) (F i \ LargeKT.slice m k) ≤
      k * (1 - c.a i + (k : ℝ)/n * ∑ v ∈ range n, |c.w v - step (k : ℝ)⁻¹ m v|) := by
  apply outside_mass c hk hn i _ (sdiff_subset ..)
  intro E he
  obtain ⟨he, hm⟩ := mem_sdiff.mp he
  have heq := (mem_slice.mp (hf i he)).2
  have hne : ¬ E ⊆ range m := fun h => hm (mem_slice.mpr ⟨h, heq⟩)
  have hlt := card_lt_card (show E ∩ range m ⊂ E from
    ⟨inter_subset_left .., fun h => hne (h.trans (inter_subset_right ..))⟩)
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [step_sum, ← div_eq_mul_inv, div_le_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
  rw [le_sub_iff_add_le]
  exact_mod_cast (show #(E ∩ range m) + 1 ≤ k by omega)

theorem star_mass (c : Cover n k F δ) (hk : 2 ≤ k) (hn : k ≤ n) (i : Fin t) :
    mass (slice n k) (tail n k (range (t-1)) (F i)) ≤
      k * (1 - c.a i + (k : ℝ)/n * ∑ v ∈ range n, |c.w v - step 1 (t-1) v|) := by
  apply outside_mass c hk hn i _ (inter_subset_right ..)
  intro E he
  have hs := (mem_powersetCard.mp (mem_inter.mp he).1).1
  have hd : Disjoint E (range (t-1)) := disjoint_left.mpr fun _ hv => (mem_sdiff.mp (hs hv)).2
  rw [step_sum, disjoint_iff_inter_eq_empty.mp hd, card_empty, Nat.cast_zero, zero_mul]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k)))

end
end FixK
