module

public import LargeKT.LowDegree
public import LargeKT.Endpoints
public import LargeKT.Anchors

/-! Nested links of ordered heads and the point-degree estimate on any remaining tail. -/

@[expose] public section

open Finset

namespace LargeKT

variable {n k t i j : ℕ} {W V : Edge} {F : Family}

theorem link_restrict (hw : W ⊆ V) :
    W.powersetCard (k - 1) ∩ pureLink V k F i = pureLink W k F i := by
  ext E
  simp only [pureLink, mem_filter, mem_inter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, powersetCard_mono hw h.1, h.2⟩⟩

theorem link_restrict_missing (hw : W ⊆ V) :
    W.powersetCard (k - 1) ∩ missingLink V k F i = missingLink W k F i := by
  ext E
  simp only [missingLink, mem_filter, mem_inter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, powersetCard_mono hw h.1, h.2⟩⟩

theorem link_density_sum (hw : W ⊆ V) (hsize : k - 1 ≤ #W) (F : Family) (i : ℕ) :
    density W (k - 1) (pureLink V k F i) +
      density W (k - 1) (missingLink V k F i) = 1 := by
  rw [density, density, mass, mass, link_restrict hw, link_restrict_missing hw,
    ← add_div, ← Nat.cast_add, pureLink, missingLink, card_filter_add_card_filter_not,
    div_self]
  exact (Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty hsize))).ne'

theorem shifted_link_mem (hs : Shifted F) (hij : i ≤ j) {E : Edge}
    (hi : i ∉ E) (hj : j ∉ E) (he : insert j E ∈ F) : insert i E ∈ F := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact he
  have h := hs he hlt (by simp [hi, hlt.ne]) (mem_insert_self ..)
  rwa [erase_insert hj] at h

theorem missingLink_mono (hs : Shifted F) (hij : i ≤ j) (hi : i ∉ V) (hj : j ∉ V) :
    missingLink V k F i ⊆ missingLink V k F j := by
  intro E he
  obtain ⟨he, hm⟩ := mem_filter.mp he
  have hsub := (mem_powersetCard.mp he).1
  exact mem_filter.mpr ⟨he, fun h => hm (shifted_link_mem hs hij
    (fun h' => hi (hsub h')) (fun h' => hj (hsub h')) h)⟩

theorem point_link_control (hk : 2 ≤ k) (hkW : 2 * k ≤ #W) (hs : Shifted F)
    (hw : W ⊆ V) (hv : ∀ x ∈ V, i < x) (hj : j ∈ W) :
    pointDensity W k F j ≤ 2 * density W (k - 1) (pureLink V k F i) := by
  have hin : i ∉ W := fun hi => (hv i (hw hi)).false
  have hcard : #(pointSlice W k j ∩ F) ≤ #(pureLink W k F i) := by
    apply card_le_card_of_injOn (fun E => E.erase j)
    · intro E he
      obtain ⟨he, hf⟩ := mem_inter.mp he
      obtain ⟨he, hj'⟩ := mem_filter.mp he
      obtain ⟨hsub, hr⟩ := mem_powersetCard.mp he
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans hsub,
        by rw [card_erase_of_mem hj', hr]⟩, hs hf (hv _ (hw hj)) ?_ hj'⟩
      exact fun h => hin (hsub h)
    · intro E he D hd e
      have h1 := (mem_filter.mp (mem_inter.mp he).1).2
      have h2 := (mem_filter.mp (mem_inter.mp hd).1).2
      simpa only [insert_erase h1, insert_erase h2] using congrArg (insert j) e
  have hsize : (#W).choose (k - 1) ≤ 2 * (#W - 1).choose (k - 1) := by
    have he := Nat.choose_mul_succ_eq (#W - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ #W)] at he
    apply Nat.le_of_mul_le_mul_right _ (show 0 < #W - (k - 1) by omega)
    rw [← he, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [pointDensity, density, mass, mass, link_restrict hw,
    pointSlice_card (by omega) hj, card_powersetCard, ← mul_div_assoc]
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
  exact_mod_cast ((Nat.mul_le_mul hcard hsize).trans_eq (by ac_rfl) :
    #(pointSlice W k j ∩ F) * (#W).choose (k - 1) ≤
      2 * #(pureLink W k F i) * (#W - 1).choose (k - 1))

end LargeKT
