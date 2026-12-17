module

public import FixK.StarTail

/-! Match exceptional colors first, then pay for all weak centers with tail edges. -/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK.Star.Input

variable {α : Type*} [DecidableEq α] {C H V : Finset α}
    {G D M : Finset (Finset α)} {k t m L A B J : ℕ}
    (b : Input C H V G D k t m L A B J)

include b

theorem early (hM : M ⊆ G) (hm : IsMatching M) :
    #M ≤ t ∧ #(C \ M.biUnion id) = t - #M := by
  have hc : #(M.biUnion id ∩ C) = #M := by
    rw [biUnion_inter, card_biUnion]
    · exact (sum_congr rfl (fun e he => b.one e (hM he))).trans (by simp)
    · intro e he f hf hne
      exact (hm he hf hne).mono inter_subset_left inter_subset_left
  have hle : #(M.biUnion id ∩ C) ≤ #C := card_le_card inter_subset_right
  rw [card_sdiff, b.colors, hc]
  rw [b.colors, hc] at hle
  exact ⟨hle,rfl⟩

theorem extend_tail (hM : M ⊆ avoid G (strong G H A)) (hm : IsMatching M)
    (hs : #M ≤ #(H \ strong G H A)) :
    ∃ e ∈ avoid G (strong G H A), Disjoint e (M.biUnion id) := by
  let Q := strong G H A
  let R := avoid G Q
  let W := M.biUnion id
  let Y := C \ W
  let U := W ∩ (H ∪ V)
  let X := R.filter fun e => ¬Disjoint e Y
  have hq : Q ⊆ H := filter_subset ..
  have hw : #(H \ Q) = #H - #Q := card_sdiff_of_subset hq
  have hmg := hM.trans (show R ⊆ G from filter_subset ..)
  have hy : #Y = t-#M := (b.early hmg hm).2
  have hle := b.weak_count
  have hsmall := b.small
  have htm := (Nat.le_mul_of_pos_left m (show 0 < 8*(k+1) by positivity)).trans hsmall
  have htm' : 2*m ≤ t := (Nat.mul_le_mul_right m (by omega : 2 ≤ 8*(k+1))).trans hsmall
  have hy' : t ≤ 2*#Y := by unfold Y; unfold Y at hy; omega
  have hne : Y.Nonempty := card_pos.mp (by have := b.ht; omega)
  have hlow : #Y * (#(H \ Q)*L) < #X := by
    have hsum := sum_lt_sum_of_nonempty hne (fun i hi =>
      b.supply Q hq i (mem_sdiff.mp hi).1)
    rw [sum_const, smul_eq_mul, ← hw] at hsum
    apply hsum.trans_le
    let f := fun i => R.filter fun e => i ∈ e
    have hd : (Y : Set α).PairwiseDisjoint f := by
      intro i hi j hj hne
      apply disjoint_left.mpr
      intro e hei hej
      obtain ⟨he, h1⟩ := mem_filter.mp hei
      have hcard := b.one e (mem_filter.mp he).1
      obtain ⟨v,hv⟩ := card_eq_one.mp hcard
      have h2 := (mem_filter.mp hej).2
      have hix := mem_inter.mpr ⟨h1, (mem_sdiff.mp hi).1⟩
      have hjx := mem_inter.mpr ⟨h2, (mem_sdiff.mp hj).1⟩
      rw [hv, mem_singleton] at hix hjx
      exact hne (hix.trans hjx.symm)
    change ∑ i ∈ Y, #(f i) ≤ #X
    rw [← card_biUnion hd]
    apply card_le_card
    intro e he
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
    obtain ⟨he,hie⟩ := mem_filter.mp hei
    exact mem_filter.mpr ⟨he, not_disjoint_iff.mpr ⟨i,hie,hi⟩⟩
  by_contra! h
  have hit : ∀ e ∈ X, ∃ v ∈ e, v ∈ U := by
    intro e he
    obtain ⟨he, hn⟩ := mem_filter.mp he
    obtain ⟨i, hi, hiy⟩ := not_disjoint_iff.mp hn
    obtain ⟨v, hv, hvw⟩ := not_disjoint_iff.mp (h e he)
    have hg := (mem_filter.mp he).1
    refine ⟨v,hv,mem_inter.mpr ⟨hvw, (mem_union.mp (b.ground e hg hv)).resolve_left ?_⟩⟩
    intro hvc
    obtain ⟨x,hx⟩ := card_eq_one.mp (b.one e hg)
    have hix := mem_inter.mpr ⟨hi, (mem_sdiff.mp hiy).1⟩
    have hvx := mem_inter.mpr ⟨hv,hvc⟩
    rw [hx, mem_singleton] at hix hvx
    exact (mem_sdiff.mp hiy).2 ((hvx.trans hix.symm) ▸ hvw)
  have hupper : #X ≤ #U * (2*A) := by
    apply (card_le_sum_degrees_of_hitting_set hit).trans
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    by_cases hh : (H \ Q).Nonempty
    · exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans
        (b.weak_degree hh (mem_inter.mp hv).2)
    · rw [not_nonempty_iff_eq_empty.mp hh, card_empty] at hs
      have hz : M = ∅ := card_eq_zero.mp (by omega)
      simp [U,W,hz] at hv
  have huc : #U ≤ (k+1)*#(H \ Q) := by
    apply (card_le_card (inter_subset_left ..)).trans
    unfold W
    rw [hm.card_biUnion (b.uniform.mono hmg)]
    exact Nat.mul_le_mul_left _ hs
  apply hlow.not_ge
  calc
    _ ≤ _ := hupper.trans (Nat.mul_le_mul_right _ huc)
    _ ≤ #Y * (#(H \ Q)*L) := by
      have hscale := b.scale.trans (Nat.mul_le_mul_right L hy')
      linarith only [Nat.mul_le_mul_left (#(H \ Q)) hscale]

theorem tails :
    ∃ M ⊆ avoid G (strong G H A), IsMatching M ∧ #M ≤ m ∧
      t-#M ≤ #(strong G H A) ∧ ∀ x ∈ C, x ∉ M.biUnion id → degree D x ≤ B := by
  let Q := strong G H A
  let R := avoid G Q
  let X := C.filter fun i => B < degree D i
  have hx : #X < m := b.few C
  have hrg : R ⊆ G := filter_subset ..
  have hground : IsOn (C ∪ (H ∪ V)) R := fun e he => b.ground e (hrg he)
  have hd (i) (hi : i ∈ X) : (k+1)*#X*J < degree R i := by
    obtain ⟨hi, hbig⟩ := mem_filter.mp hi
    have hv : avoid G H ⊆ R := by
      intro e he
      obtain ⟨he,hd⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he, hd.mono_right (filter_subset ..)⟩
    exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (by omega : #X ≤ 2*m))).trans (b.room.trans b.cutoff))
      (hbig.trans_le ((b.defects i hi).trans (card_le_card (filter_subset_filter _ hv))))
  obtain ⟨M,hM,hm,hs,hcov⟩ := cover_exceptional hground (b.uniform.mono hrg) (b.codeg.mono hrg)
    (show X ⊆ C ∪ (H ∪ V) from (filter_subset ..).trans (subset_union_left ..)) hd
  classical
  let pool := R.powerset.filter fun P => IsMatching P ∧ #P ≤ m ∧ X ⊆ P.biUnion id
  obtain ⟨P,hp,hmax⟩ := exists_max_image pool card
    ⟨M,mem_filter.mpr ⟨mem_powerset.mpr hM,hm,hs.trans hx.le,hcov⟩⟩
  obtain ⟨hp,hpm,hps,hpx⟩ := mem_filter.mp hp
  have hpr := mem_powerset.mp hp
  refine ⟨P,hpr,hpm,hps,?_,fun x hx hn => le_of_not_gt fun h =>
    hn (hpx (mem_filter.mpr ⟨hx,h⟩))⟩
  by_contra! h
  have hweak : #(H \ Q) = #H - #Q := card_sdiff_of_subset (filter_subset ..)
  have hcent := b.centers
  change #Q < t-#P at h
  have ht : #P ≤ #(H \ Q) := by omega
  obtain ⟨e,he,hdis⟩ := b.extend_tail hpr hpm ht
  have hem : e ∉ P := by
    intro hep
    have hne : e.Nonempty := card_pos.mp (by rw [b.uniform e (hrg he)]; omega)
    obtain ⟨x,hx⟩ := hne
    exact disjoint_left.mp hdis hx (mem_biUnion.mpr ⟨e,hep,hx⟩)
  apply (card_lt_card (ssubset_insert hem)).not_ge
  apply hmax
  have hl : #(H \ Q) < m := b.weak_count
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hpr),
    hpm.insert (fun _ hf => hdis.mono_right (subset_biUnion_of_mem id hf)), ?_, ?_⟩
  · rw [card_insert_of_notMem hem]; omega
  · rw [biUnion_insert]; exact hpx.trans (subset_union_right ..)

end FixK.Star.Input
