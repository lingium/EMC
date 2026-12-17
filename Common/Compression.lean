module

public import Common.Families

/-! Two-point compression and a maximum shifted family. -/

@[expose] public section

open Finset UV
open scoped FinsetFamily

namespace LargeKT

variable {n k t i j : ℕ} {E : Edge} {F : Family}

private theorem swap_edge (hi : i ∈ E) (hj : j ∉ E) :
    E.map (Equiv.swap i j).toEmbedding = (E ⊔ {j}) \ {i} := by
  have hne : i ≠ j := ne_of_mem_of_not_mem hi hj
  ext a
  change a ∈ E.map _ ↔ a ∈ (E ∪ {j}) \ {i}
  rw [mem_map_equiv]
  by_cases ha : a = i
  · subst a
    simp [hj]
  by_cases hb : a = j
  · subst a
    simp [hi, hne.symm]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

/-- A matching that uses a new edge can be pulled back by a single global transposition. -/
theorem matching_before_shift_colored {G : Fin t → Family}
    (hm : ∃ A : Fin t → Edge, (∀ r, A r ∈ 𝓒 ({i} : Edge) {j} (G r)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ A : Fin t → Edge, (∀ r, A r ∈ G r) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) := by
  obtain ⟨A, hA, hd⟩ := hm
  by_cases hall : ∀ r, A r ∈ G r
  · exact ⟨A, hall, hd⟩
  push Not at hall
  obtain ⟨r, hr⟩ := hall
  have hi : i ∈ A r := singleton_subset_iff.mp (le_of_mem_compression_of_notMem (hA r) hr)
  have hj : j ∉ A r := disjoint_singleton_left.mp
    (disjoint_of_mem_compression_of_notMem (hA r) hr)
  refine ⟨fun s => (A s).map (Equiv.swap i j).toEmbedding, ?_,
    fun _ _ h => (disjoint_map _).mpr (hd h)⟩
  intro s
  dsimp only
  by_cases hsr : s = r
  · subst s
    rw [swap_edge hi hj]
    exact sup_sdiff_mem_of_mem_compression_of_notMem (hA r) hr
  have hi' : i ∉ A s := disjoint_left.mp (hd (Ne.symm hsr)) hi
  by_cases hj' : j ∈ A s
  · rw [Equiv.swap_comm, swap_edge hj' hi']
    exact sup_sdiff_mem_of_mem_compression (hA s) (singleton_subset_iff.mpr hj')
      (disjoint_singleton_left.mpr hi')
  have hs : A s ∈ G s := by
    by_contra hc
    exact hi' (singleton_subset_iff.mp (le_of_mem_compression_of_notMem (hA s) hc))
  have hfix : (A s).map (Equiv.swap i j).toEmbedding = A s := by
    rw [map_eq_image]
    exact (image_congr (g := fun x => x) fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hi')
        (ne_of_mem_of_not_mem hx hj')).trans image_id'
  rwa [hfix]

theorem matching_before_shift (hm : HasMatching (𝓒 ({i} : Edge) {j} F) t) :
    HasMatching F t :=
  matching_before_shift_colored (G := fun _ => F) hm

theorem shift_edge (hij : i < j) (hi : i ∉ E) (hj : j ∈ E) :
    compress ({i} : Edge) {j} E = insert i (E.erase j) := by
  rw [compress_of_disjoint_of_le (disjoint_singleton_left.mpr hi)
    (singleton_subset_iff.mpr hj)]
  change (E ∪ {i}) \ {j} = _
  rw [union_singleton, sdiff_singleton_eq_erase, erase_insert_of_ne hij.ne]

theorem shift_subset_slice (hij : i < j) (hF : F ⊆ slice n k) :
    𝓒 ({i} : Edge) {j} F ⊆ slice n k := by
  intro B hB
  rcases mem_compression.mp hB with h | ⟨-, A, hA, rfl⟩
  · exact hF h.1
  obtain ⟨has, hak⟩ := mem_slice.mp (hF hA)
  refine mem_slice.mpr ⟨?_, (card_compress (by simp) A).trans hak⟩
  unfold compress
  split
  · rename_i h
    have hj := singleton_subset_iff.mp h.2
    have hi : i ∈ range n := mem_range.mpr (hij.trans (mem_range.mp (has hj)))
    exact (sdiff_subset ..).trans (union_subset has (singleton_subset_iff.mpr hi))
  · exact has

def weight (F : Family) : ℕ := ∑ E ∈ F, ∑ v ∈ E, v

theorem shift_decreases (hij : i < j) (hE : E ∈ F)
    (hmiss : compress ({i} : Edge) {j} E ∉ F) :
    weight (𝓒 ({i} : Edge) {j} F) < weight F := by
  let c := compress ({i} : Edge) {j}
  have hne : {B ∈ F | c B ∉ F}.Nonempty := ⟨E, mem_filter.mpr ⟨hE, hmiss⟩⟩
  have splitF := filter_union_filter_not_eq (s := F) (fun B => c B ∈ F)
  rw [weight, weight, compression, sum_union compress_disjoint]
  conv_rhs => rw [← splitF]
  rw [sum_union (disjoint_filter_filter_not ..), add_lt_add_iff_left, filter_image,
    sum_image compress_injOn]
  refine sum_lt_sum_of_nonempty hne ?_
  intro B hB
  obtain ⟨hb, hcb⟩ := mem_filter.mp hB
  have hcond : Disjoint ({i} : Edge) B ∧ ({j} : Edge) ≤ B := by
    by_contra h
    exact hcb (by simpa only [c, compress, ite_eq_right h] using hb)
  have hi := disjoint_singleton_left.mp hcond.1
  have hj := singleton_subset_iff.mp hcond.2
  rw [shift_edge hij hi hj, sum_insert (fun h => hi (mem_erase.mp h).2), add_comm]
  exact (Nat.add_lt_add_left hij _).trans_eq (sum_erase_add B (fun v => v) hj)

/-- Maximize cardinality first. Among the maximizers minimize total vertex weight.
This performs saturation and compression without choosing an order of moves. -/
theorem shifted_saturated_extension (hF : F ⊆ slice n k) (hfree : ¬ HasMatching F t) :
    ∃ G : Family, G ⊆ slice n k ∧ ¬ HasMatching G t ∧ #F ≤ #G ∧
      Shifted G ∧ Saturated G n k t := by
  classical
  let pool := (slice n k).powerset.filter fun G => ¬ HasMatching G t
  have mem_pool : ∀ G, G ∈ pool ↔ G ⊆ slice n k ∧ ¬ HasMatching G t := by
    simp [pool]
  have hf := (mem_pool F).mpr ⟨hF, hfree⟩
  obtain ⟨A, hA, hmax⟩ := pool.exists_max_image card ⟨F, hf⟩
  obtain ⟨G, hG, hmin⟩ := (pool.filter (fun G => #G = #A)).exists_min_image weight
    ⟨A, mem_filter.mpr ⟨hA, rfl⟩⟩
  obtain ⟨hg, heq⟩ := mem_filter.mp hG
  obtain ⟨hgn, hgt⟩ := (mem_pool G).mp hg
  refine ⟨G, hgn, hgt, (hmax F hf).trans_eq heq.symm, ?_, ?_⟩
  · intro B hb a b hab ha hb'
    rw [← shift_edge hab ha hb']
    by_contra h
    apply (shift_decreases hab hb h).not_ge
    apply hmin
    exact mem_filter.mpr ⟨(mem_pool _).mpr ⟨shift_subset_slice hab hgn,
      fun hm => hgt (matching_before_shift hm)⟩, (card_compression ..).trans heq⟩
  · intro B hb hmiss
    by_contra h
    have hle := hmax (insert B G) ((mem_pool _).mpr ⟨insert_subset hb hgn, h⟩)
    rw [card_insert_of_notMem hmiss, heq] at hle
    omega

end LargeKT
