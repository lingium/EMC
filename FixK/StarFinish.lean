module

public import FixK.StarMatch

/-! After covering exceptional centers and colors, discard the few tail
vertices of high defect and redistribute the remaining vertices. -/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK.Star.Input

variable {α : Type*} [DecidableEq α] {C H V : Finset α}
    {G D M : Finset (Finset α)} {k t m L A B J : ℕ}
    (b : Input C H V G D k t m L A B J)

include b

theorem centers_first {X : Finset α} (hx : X ⊆ strong G H A)
    (hM : M ⊆ G) (hm : IsMatching M) (hs : #M + #X ≤ 2*m)
    (hq : t-#M ≤ #(strong G H A \ M.biUnion id)) :
    ∃ P ⊆ G, M ⊆ P ∧ IsMatching P ∧ #P ≤ 2*m ∧ X ⊆ P.biUnion id ∧
      t-#P ≤ #(strong G H A \ P.biUnion id) := by
  induction X using Finset.induction_on generalizing M with
  | empty => exact ⟨M,hM,Subset.rfl,hm,by simpa using hs,empty_subset _, hq⟩
  | @insert x X hn ih =>
    rw [card_insert_of_notMem hn] at hs
    have hX := (subset_insert ..).trans hx
    by_cases hmem : x ∈ M.biUnion id
    · obtain ⟨P,hP,hmp,hp,hps,hx,hq⟩ := ih hX hM hm (by omega) hq
      exact ⟨P,hP,hmp,hp,hps,insert_subset ((biUnion_subset.mpr fun e he => subset_biUnion_of_mem id (hmp he)) hmem) hx,hq⟩
    have hx' := hx (mem_insert_self ..)
    obtain ⟨hxh, hdegree⟩ := mem_filter.mp hx'
    have hsub : links G H x ⊆ G := filter_subset ..
    have hall : M.biUnion id ⊆ C ∪ (H ∪ V) :=
      biUnion_subset.mpr fun e he => b.ground e (hM he)
    have hlarge : #(M.biUnion id) * J < degree (links G H x) x := by
      have hallx : (links G H x).filter (fun e => x ∈ e) = links G H x :=
        filter_true_of_mem fun e he => (mem_inter.mp
          (show x ∈ e ∩ H by rw [(mem_filter.mp he).2]; simp)).1
      rw [hm.card_biUnion (b.uniform.mono hM), degree, hallx]
      exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : #M ≤ 2*m))).trans
        b.room).trans_lt hdegree
    obtain ⟨e, he, hxe, hd⟩ := link_avoids (b.codeg.mono hsub)
      (mem_union_right _ (mem_union_left _ hxh)) hall hmem hlarge
    have hem : e ∉ M := fun h => hmem (mem_biUnion.mpr ⟨e,h,hxe⟩)
    have hpm := hm.insert (fun f hf => hd.mono_right (subset_biUnion_of_mem id hf))
    have hcard := card_insert_of_notMem hem
    have hh : t-#(insert e M) ≤ #(strong G H A \ (insert e M).biUnion id) := by
      have hle : (strong G H A \ M.biUnion id).erase x ⊆
          strong G H A \ (insert e M).biUnion id := by
        rw [biUnion_insert]
        intro y hy
        obtain ⟨hne, hy⟩ := mem_erase.mp hy
        obtain ⟨hyq,hym⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨hyq, fun h => ?_⟩
        have hey := (mem_union.mp h).resolve_right hym
        have heh : y ∈ e ∩ H := mem_inter.mpr ⟨hey,(mem_filter.mp hyq).1⟩
        rw [(mem_filter.mp he).2] at heh
        exact hne (mem_singleton.mp heh)
      have hc := card_le_card hle
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hx',hmem⟩)] at hc
      omega
    obtain ⟨P,hP,hmp,hp,hps,hcov,hq⟩ :=
      ih hX (insert_subset (hsub he) hM) hpm (by omega) hh
    exact ⟨P,hP,(subset_insert ..).trans hmp,hp,hps,
      insert_subset (mem_biUnion.mpr ⟨e,hmp (mem_insert_self ..),hxe⟩) hcov,hq⟩

theorem prepare :
    ∃ P ⊆ G, IsMatching P ∧ #P ≤ 2*m ∧ t-#P ≤ #(strong G H A \ P.biUnion id) ∧
      ∀ x ∈ C ∪ strong G H A, x ∉ P.biUnion id → degree D x ≤ B := by
  obtain ⟨M, hM, hm, hms, hq, hc⟩ := b.tails
  let Q := strong G H A
  let X := Q.filter fun x => B < degree D x
  have hd : Q \ M.biUnion id = Q := sdiff_eq_self_of_disjoint (by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨e,he,he'⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (mem_filter.mp (hM he)).2 he' hx)
  have hsize : #X < m := b.few Q
  obtain ⟨P,hP,hmP,hp,hps,hcov,hq⟩ := b.centers_first (X := X)
    (filter_subset ..) (hM.trans (filter_subset ..)) hm (by omega) (by rw [hd]; exact hq)
  refine ⟨P,hP,hp,hps,hq,fun x hx hn => ?_⟩
  rcases mem_union.mp hx with hx | hx
  · exact hc x hx (fun h => hn ((biUnion_subset.mpr fun e he => subset_biUnion_of_mem id (hmP he)) h))
  · exact le_of_not_gt fun h => hn (hcov (mem_filter.mpr ⟨hx,h⟩))

theorem matching : ∃ P ⊆ G, IsMatching P ∧ #P = t := by
  obtain ⟨M,hM,hm,hms,hq,hgood⟩ := b.prepare
  let W := M.biUnion id
  let C' := C \ W
  let X := V.filter fun x => B < degree D x
  have hsize : #X < m := b.few V
  have hw : #W ≤ (k+1)*(2*m) := by
    unfold W
    rw [hm.card_biUnion (b.uniform.mono hM)]
    exact Nat.mul_le_mul_left _ hms
  have hv : (k-1)*(t-#M) ≤ #(V \ (W ∪ X)) := by
    have hv1 := card_le_card_sdiff_add_card (s := V) (t := W ∪ X)
    have hv2 := card_union_le W X
    have hv3 := b.space
    have hv4 : m ≤ (k+1)*m := Nat.le_mul_of_pos_left m (Nat.succ_pos k)
    apply (Nat.mul_le_mul_left (k-1) (Nat.sub_le t #M)).trans
    rw [show (k+1)*(2*m) = 2*((k+1)*m) by ring] at hw
    rw [show 4*(k+1)*m = 4*((k+1)*m) by ring] at hv3
    omega
  obtain ⟨U, hu, hu'⟩ := exists_subset_card_eq hv
  obtain ⟨Q, hQ, hQ'⟩ := exists_subset_card_eq hq
  obtain ⟨hmt,hC⟩ := b.early hM hm
  have hqh : Q ⊆ H := hQ.trans (sdiff_subset.trans (filter_subset ..))
  have huv : U ⊆ V := hu.trans sdiff_subset
  have hc : C' ⊆ C := sdiff_subset
  have hgv := union_subset_union hqh huv
  have hsub : C' ∪ (Q ∪ U) ⊆ C ∪ (H ∪ V) := union_subset_union hc hgv
  have hdis : Disjoint (C' ∪ (Q ∪ U)) W := by
    apply disjoint_left.mpr
    intro x hx hxw
    rcases mem_union.mp hx with hx | hx
    · exact (mem_sdiff.mp hx).2 hxw
    rcases mem_union.mp hx with hx | hx
    · exact (mem_sdiff.mp (hQ hx)).2 hxw
    · exact (mem_sdiff.mp (hu hx)).2 (mem_union_left _ hxw)
  have hdeg (x) (hx : x ∈ C' ∪ (Q ∪ U)) : degree D x ≤ B := by
    have hn := disjoint_left.mp hdis hx
    rcases mem_union.mp hx with hx | hx
    · exact hgood x (mem_union_left _ (hc hx)) hn
    rcases mem_union.mp hx with hx | hx
    · exact hgood x (mem_union_right _ (mem_sdiff.mp (hQ hx)).1) hn
    · exact le_of_not_gt fun h => (mem_sdiff.mp (hu hx)).2
        (mem_union_right _ (mem_filter.mpr ⟨huv hx,h⟩))
  have hsz : (k+1)*B < (t-#M-1).descFactorial k := by
    refine b.grid.trans_le ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  have hfull : ∀ e ⊆ C' ∪ (Q ∪ U), #e = k+1 → #(e ∩ C') = 1 →
      ¬Disjoint e Q → e ∈ G ∨ e ∈ D := by
    intro e he hr hcol hhit
    have heq : e ∩ C = e ∩ C' := by
      refine Subset.antisymm ?_ (inter_subset_inter_left hc)
      intro x hx
      obtain ⟨hx,hxc⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hxc,disjoint_left.mp hdis (he hx)⟩⟩
    exact b.full e (he.trans hsub) hr (heq ▸ hcol) (fun hd => hhit (hd.mono_right hqh))
  obtain ⟨N,hN,hn,hns,hon⟩ := star_block (by have := b.hk; omega : 1 ≤ k)
    (b.dis.mono hqh huv) (b.sep.mono hc hgv) hC hQ' hu' hfull hdeg hsz
  obtain ⟨hp,hcard⟩ := join_matching hm hn
    (fun e he => card_pos.mp (by rw [b.uniform e (hM he)]; omega))
    (fun e he => hdis.mono_left (hon e he))
  exact ⟨M ∪ N, union_subset hM hN, hp, by omega⟩

end FixK.Star.Input
