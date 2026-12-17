module

public import LargeKT.Sections

/-! Counting the actual edges lost by the endpoint truncations. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {n k a M w R t : ℕ} {F : Family} {ε : ℝ}

def sectionDensity (F : Family) (k a M : ℕ) (E : Edge) :=
  centralDensity F E a M (k - #E)

def retained (F : Family) (n k a M w R : ℕ) (ε : ℝ) :=
  (observed n k a M).filter fun E =>
    Disjoint E (range w) ∧ #E ≤ R ∧ 3 * ε < sectionDensity F k a M E

def thinRows (F : Family) (k a M : ℕ) (ε : ℝ) :=
  F.filter (fun E => sectionDensity F k a M (E \ Ico a (a+M)) ≤ 3 * ε)

theorem thin_mass (hk : k ≤ n) (hf : F ⊆ slice n k) (hn : a + M ≤ n) (he : 0 ≤ ε) :
    mass (slice n k) (thinRows F k a M ε) ≤ 3 * ε := by
  let T := observed n k a M
  let B : T → Family := fun i => sectionClass n k a M i.val
  let L := thinRows F k a M ε
  have hall : L ⊆ univ.biUnion B := by
    intro E hE
    have hE' := hf (mem_filter.mp hE).1
    have hm : E \ Ico a (a+M) ∈ T := mem_image.mpr ⟨E, hE', rfl⟩
    exact mem_biUnion.mpr ⟨⟨_, hm⟩, mem_univ _, mem_filter.mpr ⟨hE', rfl⟩⟩
  have hs : ∀ i, B i ⊆ slice n k := fun i => filter_subset ..
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun _ _ hij => section_disjoint n k a M (Subtype.val_injective.ne hij)
  have hbound (i : T) : (#(B i ∩ L) : ℝ) ≤ ∑ _E ∈ B i, (0 + 3 * ε : ℝ) := by
    rw [sum_const, nsmul_eq_mul, zero_add]
    by_cases hne : (B i ∩ L).Nonempty
    · obtain ⟨E, he⟩ := hne
      obtain ⟨h1, h2⟩ := mem_inter.mp he
      have hlo := (mem_filter.mp h2).2
      rw [(mem_filter.mp h1).2] at hlo
      have hsub : L ⊆ F := filter_subset ..
      apply (Nat.cast_le.mpr (card_le_card (inter_subset_inter_left hsub))).trans
      exact (section_fraction hn i.property F).le.trans
        (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _))
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]; positivity
  have hsn : (slice n k).Nonempty := slice_nonempty (by simpa : k ≤ #(range n))
  have h := count_grouped hsn ((show L ⊆ F from filter_subset ..).trans hf) hs hd
    (δ := 0) (by rw [sdiff_eq_empty_iff_subset.mpr hall]; simp)
    (by positivity : 0 ≤ 3*ε) (fun _ => 0) (fun _ => le_rfl) hbound
  simpa only [av_const hsn, zero_add, add_zero] using h

theorem discard_mass (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : k*t ≤ n)
    (hf : F ⊆ slice n k) (hm : a + M ≤ n) (hR : 0 < R) (he : 0 ≤ ε) :
    let T := retained F n k a M w R ε
    let blocks : T → Family := fun i => sectionClass n k a M i.val
    mass (slice n k) (F \ univ.biUnion blocks) ≤
      3 * ε + (w : ℝ)/t + (↑(n-M : ℕ) : ℝ) / t / R := by
  intro T blocks
  let S := slice n k
  let bad := F \ univ.biUnion blocks
  let L := thinRows F k a M ε
  let W := range n \ Ico a (a+M)
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hkn := (Nat.le_mul_of_pos_right k ht).trans hn
  have h1 : mass S bad ≤ av S (fun E => ((if E ∈ L then 1 else 0) + (#(E ∩ range w) : ℝ)) +
      (R : ℝ)⁻¹ * #(E ∩ W)) := by
    rw [← av_indicator]
    apply av_mono
    intro E he'
    split
    · rename_i hbad
      obtain ⟨hF, hnot⟩ := mem_sdiff.mp hbad
      by_cases hthin : E ∈ L
      · rw [ite_eq_left hthin]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)
      rw [ite_eq_right hthin, zero_add]
      by_cases hw : Disjoint E (range w)
      · have hneq : R < #(E \ Ico a (a+M)) := by
          by_contra! hle
          have hd : 3 * ε < sectionDensity F k a M (E \ Ico a (a+M)) :=
            lt_of_not_ge fun h => hthin (mem_filter.mpr ⟨hF, h⟩)
          have hx : E \ Ico a (a+M) ∈ T := mem_filter.mpr ⟨mem_image.mpr
            ⟨E, hf hF, rfl⟩, hw.mono_left (sdiff_subset ..), hle, hd⟩
          exact hnot (mem_biUnion.mpr ⟨⟨_, hx⟩, mem_univ _, mem_filter.mpr ⟨hf hF, rfl⟩⟩)
        have heq : E ∩ W = E \ Ico a (a+M) := by
          unfold W
          rw [← inter_sdiff_assoc, inter_eq_left.mpr (mem_slice.mp (hf hF)).1]
        rw [heq, ← div_eq_inv_mul]
        exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) ((one_le_div hr).mpr (Nat.cast_le.mpr hneq.le))
      · have hp : 0 < #(E ∩ range w) := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hw)
        exact le_add_of_le_of_nonneg (by exact_mod_cast hp) (by positivity)
    · split <;> positivity
  rw [av_add, av_add, av_indicator, av_smul, sum_prefix_average hk hkn,
    sum_prefix_average hk hkn] at h1
  have hkn' : (k : ℝ) / n ≤ 1 / t := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr ht), one_mul]
    exact_mod_cast hn
  have hw : (#(range n ∩ range w) : ℝ) ≤ w :=
    Nat.cast_le.mpr ((card_le_card (inter_subset_right ..)).trans_eq (card_range w))
  have hW : #(range n ∩ W) = n - M := by
    have hle : Ico a (a+M) ⊆ range n := fun _ hx =>
      mem_range.mpr ((mem_Ico.mp hx).2.trans_le hm)
    rw [inter_eq_right.mpr (show W ⊆ range n from sdiff_subset ..),
      show W = _ from rfl, card_sdiff_of_subset hle, card_range, Nat.card_Ico]
    omega
  apply h1.trans
  rw [hW]
  refine add_le_add (add_le_add (thin_mass hkn hf hm he) ?_) ?_
  · exact (mul_le_mul hkn' hw (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hkn' (Nat.cast_nonneg _)).trans_eq
      (by ring)) hr.le

end

end LargeKT
