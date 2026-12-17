module

public import Common.Prefix
public import Common.Compression

/-! The two critical ground sizes. The ground sets are nested prefixes of ℕ,
so a restricted family is literally a subfamily. -/

@[expose] public section

open Finset
open scoped FinsetFamily

namespace LargeKT

variable {m n k t c : ℕ} {F : Family}

theorem pascal (a : ℕ) (hk : 1 ≤ k) :
    (a + 1).choose k = a.choose (k - 1) + a.choose k := by
  cases k with
  | zero => omega
  | succ b => exact Nat.choose_succ_succ a b

theorem star_strict_step (hk : 2 ≤ k) (ht : 2 ≤ t) (hm : k * t - 1 ≤ m) :
    star m k t < star (m + 1) k t := by
  have hkt := rank_bounds hk ht
  have hleft := Nat.choose_le_choose (k - 1) (show m - (t - 1) ≤ m - 1 by omega)
  have hp := Nat.choose_pos (show k - 1 - 1 ≤ m - 1 by omega)
  have hinc := pascal (m - 1) (show 1 ≤ k - 1 by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hinc
  have hright := Nat.choose_le_choose k (Nat.sub_le m (t - 1))
  unfold star
  rw [show m + 1 - (t - 1) = m - (t - 1) + 1 by omega, pascal _ (by omega : 1 ≤ k),
    pascal _ (by omega : 1 ≤ k)]
  omega

/-- Crossing from the clique-dominated side to the star-dominated side. -/
structure Crossing (k t c : ℕ) : Prop where
  lower : k * t ≤ c
  before : star (c - 1) k t < clique k t
  after : clique k t ≤ star c k t

theorem crossing_exists (hk : 2 ≤ k) (ht : 2 ≤ t) : ∃ c, Crossing k t c := by
  let N := k * t - 1
  have hn : k + (t - 1) ≤ N := rank_bounds hk ht
  have h0 : star N k t < clique k t := by
    change N.choose k - (N - (t - 1)).choose k < N.choose k
    have hp := Nat.choose_pos (show k ≤ N - (t - 1) by omega)
    have hp' := Nat.choose_pos (show k ≤ N by omega)
    omega
  have hge : ∀ d, d ≤ star (N + d) k t := by
    intro d
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih => exact ih.trans_lt (star_strict_step hk ht (Nat.le_add_right N d))
  have hex : ∃ m, N ≤ m ∧ clique k t ≤ star m k t :=
    ⟨N + clique k t, Nat.le_add_right .., hge _⟩
  let c := Nat.find hex
  obtain ⟨hcn, hc⟩ : N ≤ c ∧ clique k t ≤ star c k t := Nat.find_spec hex
  have hlt : N < c := hcn.lt_of_ne fun e => (h0.not_ge (e.symm ▸ hc))
  refine ⟨c, ⟨?_, ?_, ?_⟩⟩
  · dsimp [N] at hlt
    omega
  · exact lt_of_not_ge fun h =>
      Nat.find_min hex (show c - 1 < c by omega) ⟨by omega, h⟩
  · exact hc

/-- Transport the one-step Kruskal–Katona theorem from Fin m to a prefix of ℕ. -/
theorem shadow_bound {a : ℕ} {A : Family} (hA : A ⊆ slice m k)
    (hk : 1 ≤ k) (hka : k ≤ a) (ham : a ≤ m) (hsize : a.choose k ≤ #A) :
    a.choose (k - 1) ≤ #(∂ A) := by
  let f : Finset (Fin m) → Edge := image Fin.val
  let B := (univ.powersetCard k).filter fun E : Finset (Fin m) => f E ∈ A
  have hinj : Function.Injective f := image_injective Fin.val_injective
  have hcard : ∀ E, #(f E) = #E := fun _ => card_image_of_injective _ Fin.val_injective
  have hsub : A ⊆ B.image f := by
    intro E he
    obtain ⟨hs, heq⟩ := mem_slice.mp (hA he)
    have hb : ∀ v ∈ E, v < m := fun v hv => mem_range.mp (hs hv)
    have he' : f (E.attachFin hb) = E := image_val_attachFin hb
    refine mem_image.mpr ⟨E.attachFin hb, mem_filter.mpr ⟨?_, he'.symm ▸ he⟩, he'⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, (card_attachFin ..).trans heq⟩
  have hB : (B : Set (Finset (Fin m))).Sized k :=
    fun _ hb => (mem_powersetCard.mp (mem_filter.mp hb).1).2
  have hsz := hsize.trans (card_le_card hsub)
  rw [card_image_of_injective _ hinj] at hsz
  have hkk := kruskal_katona_lovasz_form hk hka ham hB hsz
  rw [Function.iterate_one] at hkk
  apply hkk.trans
  apply card_le_card_of_injOn f _ hinj.injOn
  intro E he
  obtain ⟨D, hd, hED, hde⟩ := mem_shadow_iff_exists_mem_card_add_one.mp he
  exact mem_shadow_iff_exists_mem_card_add_one.mpr
    ⟨f D, (mem_filter.mp hd).2, image_mono Fin.val hED, by rw [hcard, hcard, hde]⟩

/-- Every member of the lower shadow of the old missing edges gives a distinct
new missing edge containing the newly added vertex. -/
theorem missing_step_of_rooted
    (hroot : ∀ E ∈ F, FullRoot F n k (E ∩ range (k * t - 1)))
    (hlo : k * t - 1 ≤ m) (hhi : m < n) :
    #(slice m k \ F) + #(∂ (slice m k \ F)) ≤ #(slice (m + 1) k \ F) := by
  let A := slice m k \ F
  let newEdge : Edge → Edge := insert m
  have hsub : ∀ B ∈ ∂ A, B ⊆ range m := by
    intro B hb
    obtain ⟨E, he, hbe⟩ := exists_subset_of_mem_shadow hb
    exact hbe.trans (mem_slice.mp (mem_sdiff.mp he).1).1
  have hnew : ∀ B ∈ ∂ A, m ∉ B :=
    fun B hb hmb => (Nat.lt_irrefl m) (mem_range.mp (hsub B hb hmb))
  have hinj : Set.InjOn newEdge ↑(∂ A) := by
    intro B hb D hd he
    have he' := congrArg (fun S : Edge => S.erase m) he
    simpa only [newEdge, erase_insert (hnew B hb), erase_insert (hnew D hd)] using he'
  have hd : Disjoint A ((∂ A).image newEdge) := by
    apply disjoint_left.mpr
    intro E he he'
    obtain ⟨B, _, rfl⟩ := mem_image.mp he'
    exact Nat.lt_irrefl m (mem_range.mp
      ((mem_slice.mp (mem_sdiff.mp he).1).1 (mem_insert_self ..)))
  have hu : A ∪ (∂ A).image newEdge ⊆ slice (m + 1) k \ F := by
    apply union_subset
    · exact sdiff_subset_sdiff (slice_mono (Nat.le_succ m)) (Subset.refl _)
    refine image_subset_iff.mpr ?_
    intro B hb
    obtain ⟨E, he, hbe, hcard⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hb
    obtain ⟨he', hmiss⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨mem_slice.mpr ⟨?_, ?_⟩, ?_⟩
    · exact insert_subset (mem_range.mpr (Nat.lt_succ_self _))
        ((hsub B hb).trans (range_mono (Nat.le_succ _)))
    · exact (card_insert_of_notMem (hnew B hb)).trans
        (hcard.symm.trans (mem_slice.mp he').2)
    · intro h
      apply hmiss
      apply hroot _ h (slice_mono hhi.le he')
      intro v hv
      obtain ⟨hv', hvN⟩ := mem_inter.mp hv
      rcases mem_insert.mp hv' with rfl | hvB
      · exact ((mem_range.mp hvN).not_ge hlo).elim
      · exact hbe hvB
  have h := card_le_card hu
  rwa [card_union_of_disjoint hd, card_image_of_injOn hinj] at h

theorem missing_step (hF : F ⊆ slice n k) (hs : Shifted F) (hm : Saturated F n k t)
    (hfree : ¬ HasMatching F t) (hlo : k * t - 1 ≤ m) (hhi : m < n) :
    #(slice m k \ F) + #(∂ (slice m k \ F)) ≤ #(slice (m + 1) k \ F) :=
  missing_step_of_rooted (fun _ => complete_root hF hs hm hfree) hlo hhi

theorem missing_propagation_of_rooted (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hroot : ∀ E ∈ F, FullRoot F n k (E ∩ range (k * t - 1)))
    (hc : k * t - 1 ≤ c) (hbase : (c - (t - 1)).choose k ≤ #(slice c k \ F))
    (hcm : c ≤ m) (hmn : m ≤ n) :
    (m - (t - 1)).choose k ≤ #(slice m k \ F) := by
  induction m, hcm using Nat.le_induction with
  | base => exact hbase
  | succ m hcm ih =>
    have hmt := rank_bounds hk ht
    have ih' := ih (by omega)
    have hkk := shadow_bound (sdiff_subset (s := slice m k) (t := F))
      (by omega : 1 ≤ k) (by omega : k ≤ m - (t - 1)) (Nat.sub_le ..) ih'
    rw [show m + 1 - (t - 1) = m - (t - 1) + 1 by omega, pascal _ (by omega : 1 ≤ k),
      add_comm]
    exact (Nat.add_le_add ih' hkk).trans
      (missing_step_of_rooted hroot (hc.trans hcm) hmn)

theorem missing_propagation (hk : 2 ≤ k) (ht : 2 ≤ t) (hF : F ⊆ slice n k)
    (hs : Shifted F) (hm : Saturated F n k t) (hfree : ¬ HasMatching F t)
    (hc : k * t - 1 ≤ c) (hbase : (c - (t - 1)).choose k ≤ #(slice c k \ F))
    (hcm : c ≤ m) (hmn : m ≤ n) :
    (m - (t - 1)).choose k ≤ #(slice m k \ F) :=
  missing_propagation_of_rooted hk ht (fun _ => complete_root hF hs hm hfree) hc hbase hcm hmn

/-- It suffices to prove the claimed bound at the two adjacent crossing sizes. -/
theorem two_critical_sizes (hk : 2 ≤ k) (ht : 2 ≤ t) (hc : Crossing k t c)
    (hbefore : EMC (c - 1) k t) (hafter : EMC c k t) (n : ℕ) : EMC n k t := by
  intro F hf hfree
  by_cases h : n < c
  · have hcl := hbefore F (hf.trans (slice_mono (by omega))) hfree
    rw [bound, max_eq_left hc.before.le] at hcl
    exact hcl.trans (le_max_left ..)
  obtain ⟨G, hg, hgt, hsize, hs, hm⟩ := shifted_saturated_extension hf hfree
  have hrestrict := hafter (slice c k ∩ G) (inter_subset_left ..)
    (fun h' => hgt (h'.mono (inter_subset_right ..)))
  rw [bound, max_eq_right hc.after, star] at hrestrict
  have hbase : (c - (t - 1)).choose k ≤ #(slice c k \ G) := by
    have hid := card_sdiff_add_card_inter (slice c k) G
    rw [card_slice] at hid
    have hle := Nat.choose_le_choose k (Nat.sub_le c (t - 1))
    omega
  have hfinal := missing_propagation hk ht hg hs hm hgt
    ((Nat.sub_le ..).trans hc.lower) hbase (le_of_not_gt h) (le_refl n)
  have heq := card_sdiff_add_card_inter (slice n k) G
  rw [card_slice, inter_eq_right.mpr hg] at heq
  apply hsize.trans
  apply le_trans _ (le_max_right ..)
  unfold star
  omega

end LargeKT
