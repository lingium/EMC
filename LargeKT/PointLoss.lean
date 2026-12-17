module

public import LargeKT.Links

/-! Exact deletion and maximum-link estimates on arbitrary ordered ground sets. -/

@[expose] public section

open Finset

namespace LargeKT

variable {F D : Family} {Q W : Edge} {i j k n s : ℕ}

theorem mass_mul (h : k ≤ #Q) (F : Family) :
    density Q k F * (#Q).choose k = #(Q.powersetCard k ∩ F) := by
  rw [density, mass, card_powersetCard, div_mul_cancel₀ _ (Nat.cast_pos.mpr (Nat.choose_pos h)).ne']

private theorem erase_point_card (hi : i ∈ Q) (hk : 1 ≤ k) (hq : Q ⊆ range n) :
    #(pointSlice Q k i ∩ (slice n k \ F)) = #(missingLink (Q.erase i) k F i) := by
  refine card_bij' (fun E _ => E.erase i) (fun A _ => insert i A) ?_ ?_ ?_ ?_
  · intro E he
    obtain ⟨hp, hD⟩ := mem_inter.mp he
    obtain ⟨he, hiE⟩ := mem_filter.mp hp
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase i hs,
      by rw [card_erase_of_mem hiE, hc]⟩, ?_⟩
    rw [insert_erase hiE]
    exact (mem_sdiff.mp hD).2
  · intro A ha
    obtain ⟨hA, hf⟩ := mem_filter.mp ha
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
    have hia : i ∉ A := fun h => notMem_erase _ _ (hs h)
    have he : insert i A ∈ Q.powersetCard k := mem_powersetCard.mpr
      ⟨insert_subset hi (hs.trans (erase_subset ..)),
       by rw [card_insert_of_notMem hia, hc, Nat.sub_add_cancel hk]⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨he, mem_insert_self ..⟩,
      mem_sdiff.mpr ⟨powersetCard_mono hq he, hf⟩⟩
  · exact fun _ h => insert_erase (mem_filter.mp (mem_inter.mp h).1).2
  · exact fun _ ha => erase_insert (fun h =>
      notMem_erase _ _ ((mem_powersetCard.mp (mem_filter.mp ha).1).1 h))

theorem point_loss (hi : i ∈ Q) (hk : 1 ≤ k) (hq : Q ⊆ range n) (F : Family) :
    pointDensity Q k (slice n k \ F) i =
      density (Q.erase i) (k - 1) (missingLink Q k F i) := by
  rw [pointDensity, mass, pointSlice_card hk hi, erase_point_card hi hk hq,
    density, mass, link_restrict_missing (erase_subset ..), card_powersetCard, card_erase_of_mem hi]

private theorem point_partition (Q : Edge) (k i : ℕ) (D : Family) :
    #(pointSlice Q k i ∩ D) + #((Q.erase i).powersetCard k ∩ D) = #(Q.powersetCard k ∩ D) := by
  have he : (Q.erase i).powersetCard k ∩ D = (Q.powersetCard k ∩ D).filter (i ∉ ·) := by
    ext E
    simp only [mem_powersetCard, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨h, hc⟩, hd⟩
      exact ⟨⟨⟨h.trans (erase_subset ..), hc⟩, hd⟩, fun h' => notMem_erase _ _ (h h')⟩
    · rintro ⟨⟨⟨h, hc⟩, hd⟩, hi⟩
      exact ⟨⟨fun _ hx => mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hi, h hx⟩, hc⟩, hd⟩
  rw [he, pointSlice, filter_inter]
  exact card_filter_add_card_filter_not (fun E : Edge => i ∈ E)

/-- Split the average according to whether i is present. -/
theorem point_identity (hk : 1 ≤ k) (hq : k < #Q) (hi : i ∈ Q) (D : Family) :
    (#Q : ℝ) * (density Q k D - density (Q.erase i) k D) =
      k * (pointDensity Q k D i - density (Q.erase i) k D) := by
  have he : k ≤ #(Q.erase i) := by rw [card_erase_of_mem hi]; omega
  have hp : (0 : ℝ) < #Q := Nat.cast_pos.mpr (by omega)
  have hcard : (0 : ℝ) < #(pointSlice Q k i) := by
    rw [pointSlice_card hk hi]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have htotal : (0 : ℝ) < (#Q).choose k := Nat.cast_pos.mpr (Nat.choose_pos hq.le)
  have hpt : (#Q : ℝ) * #(pointSlice Q k i) = k * ((#Q).choose k : ℝ) := by
    rw [pointSlice_ratio hk hi, card_powersetCard]
    field_simp
  have hrest : (#(pointSlice Q k i) : ℝ) + (#(Q.erase i)).choose k = (#Q).choose k := by
    have hc := point_partition Q k i (Q.powersetCard k)
    have hsub : pointSlice Q k i ⊆ Q.powersetCard k := filter_subset ..
    rw [inter_eq_left.mpr hsub, inter_eq_left.mpr (powersetCard_mono (erase_subset ..)),
      inter_self, card_powersetCard, card_powersetCard] at hc
    exact_mod_cast hc
  have hsum : pointDensity Q k D i * #(pointSlice Q k i) +
      density (Q.erase i) k D * (#(Q.erase i)).choose k = density Q k D * (#Q).choose k := by
    rw [pointDensity, mass, div_mul_cancel₀ _ hcard.ne', mass_mul he, mass_mul hq.le,
      ← Nat.cast_add, point_partition]
  apply mul_right_cancel₀ htotal.ne'
  linarith only [congrArg (fun x : ℝ => x * #Q) hsum,
    congrArg (fun x : ℝ => x * pointDensity Q k D i) hpt,
    congrArg (fun x : ℝ => x * density (Q.erase i) k D) hpt,
    congrArg (fun x : ℝ => x * #Q * density (Q.erase i) k D) hrest]

theorem vertex_deletion (hk : 1 ≤ k) (hs : 2 ≤ s) (hsize : #Q = k*s) (hi : i ∈ Q)
    (D : Family) :
    (s : ℝ) * density Q k D = pointDensity Q k D i +
      ((s : ℝ) - 1) * density (Q.erase i) k D := by
  have h2 := Nat.mul_le_mul_left k hs
  rw [Nat.mul_two] at h2
  have he := point_identity hk (by omega) hi D
  rw [hsize, Nat.cast_mul] at he
  apply mul_left_cancel₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne'
  linarith

theorem one_vertex_change (hk : 1 ≤ k) (hs : 1 ≤ s) (hsize : k * s < #Q) (hi : i ∈ Q)
    (D : Family) : |density Q k D - density (Q.erase i) k D| ≤ 1 / (s : ℝ) := by
  have hks := Nat.le_mul_of_pos_right k hs
  have he := point_identity hk (by omega) hi D
  have h1 : |pointDensity Q k D i - density (Q.erase i) k D| ≤ 1 := by
    rw [abs_le]
    have hp : 0 ≤ pointDensity Q k D i := mass_nonneg ..
    have hp' : pointDensity Q k D i ≤ 1 := mass_le_one ..
    have hf : 0 ≤ density (Q.erase i) k D := mass_nonneg ..
    have hf' : density (Q.erase i) k D ≤ 1 := mass_le_one ..
    constructor <;> linarith
  have h2 := congrArg abs he
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul (k : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at h2
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (show 0 < #Q by omega) :
    (0 : ℝ) < #Q)).mp
  rw [h2, ← mul_div_assoc, mul_one, le_div_iff₀ (Nat.cast_pos.mpr hs)]
  have h3 : (k : ℝ) * s ≤ #Q := by exact_mod_cast hsize.le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans (by simpa using h3)

theorem loss_le_last (hk : 2 ≤ k) (hF : F ⊆ slice n k) (hsh : Shifted F)
    (hq : Q ⊆ range n) (hw : W ⊆ Q) (hi : i ∈ W) (hij : i ≤ j) :
    pointDensity W k (slice n k \ F) i ≤
      density (W.erase i) (k-1) (missingLink Q k F j) := by
  rw [point_loss hi (by omega) (hw.trans hq), density, density, mass, mass]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro E he
  obtain ⟨he, hm⟩ := mem_inter.mp he
  obtain ⟨he', hm⟩ := mem_filter.mp hm
  have hE := mem_powersetCard.mp he
  refine mem_inter.mpr ⟨he, mem_filter.mpr ⟨powersetCard_mono hw he', ?_⟩⟩
  intro h
  have hie : i ∉ E := fun hx => notMem_erase _ _ (hE.1 hx)
  have hje : j ∉ E := by
    intro hx
    have hc := (mem_slice.mp (hF h)).2
    rw [insert_eq_of_mem hx, hE.2] at hc
    omega
  exact hm (shifted_link_mem hsh hij hie hje h)

theorem loss_after_restriction (hk : 2 ≤ k) (hs : 1 ≤ s) (hsize : #W = k*s)
    (hF : F ⊆ slice n k) (hsh : Shifted F) (hq : Q ⊆ range n)
    (hw : W ⊆ Q) (hi : i ∈ W) (hij : i ≤ j) :
    pointDensity W k (slice n k \ F) i ≤
      density W (k-1) (missingLink Q k F j) + 1 / (s : ℝ) := by
  apply (loss_le_last hk hF hsh hq hw hi hij).trans
  have hlt : (k-1)*s < #W := by rw [hsize]; exact Nat.mul_lt_mul_of_pos_right (by omega) hs
  have hl := (abs_le.mp (one_vertex_change (by omega : 1 ≤ k-1) hs hlt hi
    (missingLink Q k F j))).1
  linarith

theorem last_loss_on_full (hk : 2 ≤ k) (hs : 1 ≤ s) (hsize : #Q = k*s)
    (hq : Q ⊆ range n) (hi : i ∈ Q) (F : Family) :
    density Q (k-1) (missingLink Q k F i) ≤
      pointDensity Q k (slice n k \ F) i + 1 / (s : ℝ) := by
  rw [point_loss hi (by omega) hq]
  have hlt : (k-1)*s < #Q := by rw [hsize]; exact Nat.mul_lt_mul_of_pos_right (by omega) hs
  have hl := (abs_le.mp (one_vertex_change (by omega : 1 ≤ k-1) hs hlt hi
    (missingLink Q k F i))).2
  linarith

end LargeKT
