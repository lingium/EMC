module

public import Common.Star

/-! Bounds on the density of complete roots by counting edges in successive layers. -/

@[expose] public section

open Finset

namespace LargeKT

variable {F : Family} {N m n k t i : ℕ}

/-- Remove the largest vertex from every edge with prescribed maximum m. -/
def lastLink (F : Family) (m k : ℕ) : Family :=
  (slice m (k - 1)).filter (fun A => insert m A ∈ F)

theorem count_layer (F : Family) (m : ℕ) (hk : 1 ≤ k) :
    #(slice (m + 1) k ∩ F) = #(slice m k ∩ F) + #(lastLink F m k) := by
  have hsub : slice m k ∩ F ⊆ slice (m + 1) k ∩ F :=
    inter_subset_inter_right (slice_mono (Nat.le_succ _))
  have he : #(lastLink F m k) = #((slice (m + 1) k ∩ F) \ (slice m k ∩ F)) := by
    refine card_bij' (fun A _ => insert m A) (fun B _ => B.erase m) ?_ ?_ ?_ ?_
    · intro A ha
      obtain ⟨ha', hf⟩ := mem_filter.mp ha
      obtain ⟨has, hak⟩ := mem_slice.mp ha'
      have hm : m ∉ A := fun h => (Nat.lt_irrefl _) (mem_range.mp (has h))
      refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_slice.mpr ⟨insert_subset
        (mem_range.mpr (Nat.lt_succ_self _)) (has.trans (range_mono (Nat.le_succ _))), ?_⟩, hf⟩, ?_⟩
      · rw [card_insert_of_notMem hm, hak, Nat.sub_add_cancel hk]
      · intro h
        exact Nat.lt_irrefl m (mem_range.mp ((mem_slice.mp
          (mem_inter.mp h).1).1 (mem_insert_self ..)))
    · intro B hb
      obtain ⟨hb', hc⟩ := mem_sdiff.mp hb
      obtain ⟨hb'', hf⟩ := mem_inter.mp hb'
      obtain ⟨hbs, hbk⟩ := mem_slice.mp hb''
      have hs : B.erase m ⊆ range m := by
        intro x hx
        obtain ⟨hne, hx⟩ := mem_erase.mp hx
        exact mem_range.mpr ((Nat.le_of_lt_succ (mem_range.mp (hbs hx))).lt_of_ne hne)
      have hm : m ∈ B := by
        by_contra h
        rw [erase_eq_of_notMem h] at hs
        exact hc (mem_inter.mpr ⟨mem_slice.mpr ⟨hs, hbk⟩, hf⟩)
      exact mem_filter.mpr ⟨mem_slice.mpr ⟨hs, by rw [card_erase_of_mem hm, hbk]⟩,
        by rwa [insert_erase hm]⟩
    · intro A ha
      exact erase_insert (fun h => Nat.lt_irrefl m
        (mem_range.mp ((mem_slice.mp (mem_filter.mp ha).1).1 h)))
    · intro B hb
      refine insert_erase ?_
      obtain ⟨h, h'⟩ := mem_sdiff.mp hb
      obtain ⟨hs, hf⟩ := mem_inter.mp h
      obtain ⟨hs, hk'⟩ := mem_slice.mp hs
      by_contra hm
      apply h'
      refine mem_inter.mpr ⟨mem_slice.mpr ⟨?_, hk'⟩, hf⟩
      intro x hx
      exact mem_range.mpr ((Nat.le_of_lt_succ (mem_range.mp (hs hx))).lt_of_ne
        (ne_of_mem_of_not_mem hx hm))
  rw [he, add_comm (#(slice m k ∩ F)), card_sdiff_add_card_eq_card hsub]

private theorem link_avoid (hs : Shifted F) (hi : i ≤ m) :
    #{A ∈ lastLink F (m + 1) k | i ∉ A} ≤ #(lastLink F m k) := by
  apply card_le_card_of_injOn (map (Equiv.swap i m).toEmbedding) _ (map_injective _).injOn
  intro A ha
  obtain ⟨ha, hia⟩ := mem_filter.mp ha
  obtain ⟨ha, hf⟩ := mem_filter.mp ha
  obtain ⟨ha, hak⟩ := mem_slice.mp ha
  have hm : m + 1 ∉ A := fun h => Nat.lt_irrefl _ (mem_range.mp (ha h))
  have shift : ∀ j ≤ m, j ∉ A → insert j A ∈ F := by
    intro j hj hja
    have hlt := Nat.lt_succ_of_le hj
    have hz := hs hf hlt (by simp [hlt.ne, hja]) (mem_insert_self ..)
    rwa [erase_insert hm] at hz
  refine mem_filter.mpr ⟨mem_slice.mpr ⟨?_, by rw [card_map, hak]⟩, ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    have hxi := ne_of_mem_of_not_mem hx hia
    have hxm := mem_range.mp (ha hx)
    simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_def, ite_eq_right hxi, mem_range]
    split <;> omega
  by_cases hma : m ∈ A
  · have he : insert m (A.map (Equiv.swap i m).toEmbedding) = insert i A := by
      ext x
      by_cases hxi : x = i
      · subst x
        simp [mem_map_equiv, hma]
      by_cases hxm : x = m
      · subst x
        simp [hma]
      simp [mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hxi hxm, hxi, hxm]
    rw [he]
    exact shift i hi hia
  · have he : A.map (Equiv.swap i m).toEmbedding = A := by
      ext x
      simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs <;> grind
    rw [he]
    exact shift m le_rfl hma

private theorem count_omissions (F : Family) (m k : ℕ) :
    ∑ i ∈ range m, #{A ∈ lastLink F m k | i ∉ A} = #(lastLink F m k) * (m - (k - 1)) := by
  calc
    _ = ∑ i ∈ range m, ∑ A ∈ lastLink F m k, if i ∉ A then (1 : ℕ) else 0 := by
      simp only [sum_boole, Nat.cast_id]
    _ = ∑ _A ∈ lastLink F m k, (m - (k - 1)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A ha
      obtain ⟨hsub, hcard⟩ := mem_slice.mp (mem_filter.mp ha).1
      rw [sum_boole, Nat.cast_id, filter_notMem_eq_sdiff, card_sdiff_of_subset hsub,
        card_range, hcard]
    _ = _ := by simp

theorem lastLink_step (hs : Shifted F) (hkm : k - 1 ≤ m) :
    #(lastLink F (m + 1) k) * m.choose (k - 1) ≤
      #(lastLink F m k) * (m + 1).choose (k - 1) := by
  have h : #(lastLink F (m + 1) k) * (m + 1 - (k - 1)) ≤
      #(lastLink F m k) * (m + 1) := by
    rw [← count_omissions, Nat.mul_comm (#(lastLink F m k))]
    exact (sum_le_sum (s := range (m + 1)) (fun i hi =>
        link_avoid (F := F) (k := k) hs (Nat.le_of_lt_succ (mem_range.mp hi)))).trans_eq
      (by simp)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m + 1 - (k - 1) by omega)
  rw [Nat.mul_assoc _ ((m + 1).choose _), ← Nat.choose_mul_succ_eq]
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    Nat.mul_le_mul_right (m.choose (k - 1)) h

theorem lastLink_density (hs : Shifted F) (hk : k - 1 ≤ N) (hn : N ≤ n) :
    #(lastLink F n k) * N.choose (k - 1) ≤ #(lastLink F N k) * n.choose (k - 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h := lastLink_step hs (hk.trans hm)
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (hk.trans hm))
    calc
      _ = #(lastLink F (m + 1) k) * m.choose (k - 1) * N.choose (k - 1) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = #(lastLink F m k) * N.choose (k - 1) * (m + 1).choose (k - 1) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

/-- The density of the first outer link controls all outer layers together. -/
theorem outer_layers (hs : Shifted F) (hk : 1 ≤ k) (hN : k - 1 ≤ N) (hn : N ≤ n) :
    #(slice n k ∩ F) * N.choose (k - 1) ≤
      #(slice N k ∩ F) * N.choose (k - 1) + #(lastLink F N k) * (n.choose k - N.choose k) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h := lastLink_density hs hN hm
    have hle := Nat.choose_le_choose k hm
    rw [count_layer F m hk, pascal _ hk, Nat.add_sub_assoc hle, Nat.mul_add, Nat.add_mul]
    omega

/-- Exact cross-multiplied form of the lower bound on the complete root density. -/
theorem clique_deficit_budget (hf : F ⊆ slice n k) (hs : Shifted F)
    (hk : 1 ≤ k) (hN : k - 1 ≤ N) (hn : N ≤ n) (hex : N.choose k < #F) :
    #(slice N k \ F) * N.choose (k - 1) <
      #(lastLink F N k) * (n.choose k - N.choose k) := by
  have he := outer_layers hs hk hN hn
  rw [inter_eq_right.mpr hf] at he
  have hid := card_sdiff_add_card_inter (slice N k) F
  rw [card_slice] at hid
  have hlt := Nat.mul_lt_mul_of_pos_right hex (Nat.choose_pos hN)
  rw [← hid, Nat.add_mul] at hlt
  omega

theorem lastLink_fullRoot (hf : F ⊆ slice n k) (hs : Shifted F)
    (hm : Saturated F n k t) (hfree : ¬ HasMatching F t)
    {A : Edge} (ha : A ∈ lastLink F (k * t - 1) k) : FullRoot F n k A := by
  have h := complete_root hf hs hm hfree (mem_filter.mp ha).2
  have he : insert (k * t - 1) A ∩ range (k * t - 1) = A := by
    ext i
    simp only [mem_inter, mem_insert]
    have ht := (mem_slice.mp (mem_filter.mp ha).1).1
    have hi := @ht i
    simp only [mem_range] at hi ⊢
    exact ⟨fun h' => h'.1.resolve_left (ne_of_lt h'.2), fun ha' => ⟨.inr ha', hi ha'⟩⟩
  rwa [he] at h

end LargeKT
