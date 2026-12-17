module

public import Common.Reduction

/-! A colored reduction for the fixed-rank bound. -/

@[expose] public section

open Finset LargeKT

namespace FixK

/-- The colors are labelled. Different colors may have identical edge sets. -/
def HasRainbow {t : ℕ} (F : Fin t → Family) : Prop :=
  ∃ E : Fin t → Edge, (∀ i, E i ∈ F i) ∧ Pairwise (fun i j => Disjoint (E i) (E j))

def Holds (n k t : ℕ) : Prop :=
  ∀ F : Fin t → Family, (∀ i, F i ⊆ slice n k) → ¬ HasRainbow F →
    ∃ i, #(F i) ≤ bound n k t

variable {n k t : ℕ} {F G : Fin t → Family}

theorem HasRainbow.mono (h : HasRainbow F) (hFG : ∀ i, F i ⊆ G i) : HasRainbow G := by
  obtain ⟨E, he, hd⟩ := h
  exact ⟨E, fun i => hFG i (he i), hd⟩

/-- Assigning the same family to every color turns a rainbow matching into a matching. -/
theorem Holds.ordinary (h : Holds n k t) : EMC n k t := by
  intro A hA hfree
  obtain ⟨_, hi⟩ := h (fun _ => A) (fun _ => hA) hfree
  exact hi

theorem rainbow_of_capacity (hs : ∀ i, Shifted (F i)) {A : Fin t → Edge}
    (ha : ∀ i, A i ∈ F i) (hc : ∀ x, ∑ i, #(A i ∩ range x) ≤ x) : HasRainbow F :=
  prefix_allocation_colored F hs A ha hc

theorem rainbow_of_core (hf : ∀ i, F i ⊆ slice n k) (hs : ∀ i, Shifted (F i))
    {A : Fin t → Edge} (ha : ∀ i, A i ∈ F i)
    (hc : ∀ x ≤ k*t-1, ∑ i, #(A i ∩ range x) ≤ x) : HasRainbow F := by
  apply rainbow_of_capacity hs ha
  intro x
  by_cases hx : x ≤ k*t-1
  · exact hc x hx
  calc
    _ ≤ ∑ _ : Fin t, k := sum_le_sum fun i _ =>
      (card_le_card (inter_subset_left ..)).trans_eq (mem_slice.mp (hf i (ha i))).2
    _ = k * t := by simp [Nat.mul_comm]
    _ ≤ x := by omega

theorem holds_small (ht : 0 < t) (h : n ≤ k*t-1) : Holds n k t := by
  intro F hf _
  let i : Fin t := ⟨0, ht⟩
  refine ⟨i, (card_le_card (hf i)).trans ?_⟩
  rw [card_slice]
  exact (Nat.choose_le_choose k h).trans (le_max_left ..)

open UV
open scoped FinsetFamily

variable {i j : ℕ}

theorem rainbow_before_shift
    (hm : HasRainbow (fun r => 𝓒 ({i} : Edge) {j} (F r))) : HasRainbow F :=
  matching_before_shift_colored (G := F) hm

private theorem weight_nonincrease (hij : i < j) (A : Family) :
    weight (𝓒 ({i} : Edge) {j} A) ≤ weight A := by
  by_cases h : ∀ E ∈ A, compress ({i} : Edge) {j} E ∈ A
  · have hs : 𝓒 ({i} : Edge) {j} A ⊆ A := by
      intro B hb
      rcases mem_compression.mp hb with hb | ⟨_, E, hE, rfl⟩
      · exact hb.1
      · exact h E hE
    exact le_of_eq (congrArg weight (eq_of_subset_of_card_le hs (card_compression ..).ge))
  push Not at h
  obtain ⟨_, he, hm⟩ := h
  exact (shift_decreases hij he hm).le

/-- One common transposition acts on all colors. The sum of the weights
strictly decreases whenever at least one of the colors changes. -/
theorem simultaneous_shift {F : Fin t → Family} (hf : ∀ i, F i ⊆ slice n k) (hfree : ¬ HasRainbow F) :
    ∃ G : Fin t → Family, (∀ i, G i ⊆ slice n k) ∧ ¬ HasRainbow G ∧
      (∀ i, #(G i) = #(F i)) ∧ ∀ i, Shifted (G i) := by
  classical
  by_cases h : ∀ i, Shifted (F i)
  · exact ⟨F, hf, hfree, fun _ => rfl, h⟩
  unfold Shifted at h
  push Not at h
  obtain ⟨r, E, he, a, b, hab, ha, hb, hmiss⟩ := h
  let A := fun i => 𝓒 ({a} : Edge) {b} (F i)
  have hdrop : (∑ i, weight (A i)) < ∑ i, weight (F i) := by
    rw [← shift_edge hab ha hb] at hmiss
    exact sum_lt_sum (fun i _ => weight_nonincrease hab (F i))
      ⟨r, mem_univ _, shift_decreases hab he hmiss⟩
  obtain ⟨G, hg, hgt, hsize, hs⟩ := simultaneous_shift (F := A)
    (fun i => shift_subset_slice hab (hf i)) (fun hm => hfree (rainbow_before_shift hm))
  exact ⟨G, hg, hgt, fun i => (hsize i).trans (card_compression ..), hs⟩
termination_by ∑ i, weight (F i)

/-- Close each row under completing its initial trace. A matching in the
closure gives a feasible list of prefixes in the original system. -/
theorem rooted_extension (hf : ∀ i, F i ⊆ slice n k) (hfree : ¬ HasRainbow F)
    (hs : ∀ i, Shifted (F i)) :
    ∃ G : Fin t → Family, (∀ i, G i ⊆ slice n k) ∧ ¬ HasRainbow G ∧
      (∀ i, F i ⊆ G i) ∧ ∀ i, ∀ E ∈ G i, FullRoot (G i) n k (E ∩ range (k*t-1)) := by
  classical
  let N := k*t-1
  let G := fun i => (slice n k).filter fun B => ∃ E ∈ F i, E ∩ range N ⊆ B
  refine ⟨G, fun _ => filter_subset .., ?_, fun i E he =>
    mem_filter.mpr ⟨hf i he, E, he, inter_subset_left ..⟩, ?_⟩
  · rintro ⟨A, ha, hd⟩
    choose B hB hb using fun i => (mem_filter.mp (ha i)).2
    apply hfree
    refine rainbow_of_core hf hs hB (fun x hx => le_trans ?_ (matching_capacity hd x))
    apply sum_le_sum
    intro i _
    exact card_le_card fun v hv => mem_inter.mpr
      ⟨hb i (inter_subset_inter_left (range_mono hx) hv), (mem_inter.mp hv).2⟩
  · intro i E he D hd hsub
    obtain ⟨B, hb, hbe⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨hd, B, hb, fun v hv =>
      hsub (mem_inter.mpr ⟨hbe hv, (mem_inter.mp hv).2⟩)⟩

/-- No condition on the relative sizes of the colors is needed. -/
theorem two_critical_sizes {c : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hc : Crossing k t c)
    (hbefore : Holds (c-1) k t) (hafter : Holds c k t) (n : ℕ) : Holds n k t := by
  intro F hf hfree
  by_cases h : n < c
  · obtain ⟨i, hi⟩ := hbefore F (fun i => (hf i).trans (slice_mono (by omega))) hfree
    rw [bound, max_eq_left hc.before.le] at hi
    exact ⟨i, hi.trans (le_max_left ..)⟩
  obtain ⟨A, ha, hta, hcard, hs⟩ := simultaneous_shift hf hfree
  obtain ⟨G, hg, htg, hsub, hr⟩ := rooted_extension ha hta hs
  obtain ⟨i, hi⟩ := hafter (fun i => slice c k ∩ G i) (fun _ => inter_subset_left ..)
    (fun hm => htg (hm.mono fun _ => inter_subset_right ..))
  rw [bound, max_eq_right hc.after, LargeKT.star] at hi
  have hbase : (c - (t-1)).choose k ≤ #(slice c k \ G i) := by
    have hid := card_sdiff_add_card_inter (slice c k) (G i)
    rw [card_slice] at hid
    have hle := Nat.choose_le_choose k (Nat.sub_le c (t-1))
    omega
  have hfinal := missing_propagation_of_rooted hk ht (hr i)
    ((Nat.sub_le ..).trans hc.lower) hbase (le_of_not_gt h) (le_refl n)
  have heq := card_sdiff_add_card_inter (slice n k) (G i)
  rw [card_slice, inter_eq_right.mpr (hg i)] at heq
  refine ⟨i, ?_⟩
  rw [← hcard i]
  apply (card_le_card (hsub i)).trans
  apply le_trans _ (le_max_right ..)
  unfold LargeKT.star
  omega

end FixK
