module

public import FixK.CliqueMatch

/-! Complete an exterior matching on the unoccupied part of the dense core. -/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]
  {C C' : Finset ι} {V Q U : Finset α} {H M : Finset (Finset (ι ⊕ α))}
  {k t n m A β p : ℕ}

private theorem exterior_uses {e : Finset (ι ⊕ α)} (he : e ∈ allRows C V k)
    (he' : e ∉ allRows C U k) : #(e ∩ U.image Sum.inr) ≤ k-1 := by
  obtain ⟨v, hv, hv'⟩ := outside_hits he he'
  have hsize := allRows_uniform _ he
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #(e ∩ C.image Sum.inl) by rw [one_color _ he]; omega)
  obtain ⟨ha, hac⟩ := mem_inter.mp ha
  have hav : Disjoint (C.image (Sum.inl : ι → ι ⊕ α)) (U.image Sum.inr) := disjoint_ground C U
  have hne : Sum.inr v ≠ a := by
    rintro rfl
    simp at hac
  have hvu : Sum.inr v ∉ U.image (Sum.inr : α → ι ⊕ α) := by simpa using (mem_sdiff.mp hv).2
  have hs : e ∩ U.image Sum.inr ⊆ (e.erase a).erase (Sum.inr v) := by
    intro x hx
    obtain ⟨hxe, hxu⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hxu hvu,
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hxu (disjoint_left.mp hav hac), hxe⟩⟩
  have h := card_le_card hs
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hv'⟩), card_erase_of_mem ha, hsize] at h
  exact h

private theorem unused_card {γ δ : Type*} [DecidableEq δ]
    (X : Finset γ) (W : Finset δ) {f : γ → δ} (hf : Function.Injective f) :
    #{v ∈ X | f v ∉ W} = #(X.image f \ W) := by
  have he : (X.filter fun v => f v ∉ W).image f = X.image f \ W := by
    ext y
    simp only [mem_image, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨v, ⟨hv, hn⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, hn⟩
    · rintro ⟨⟨v, hv, rfl⟩, hn⟩
      exact ⟨v, ⟨hv, hn⟩, rfl⟩
  rw [← he, card_image_of_injective _ hf]

namespace CliqueInput

variable (b : CliqueInput C V Q H k t n m A β p)

include b

theorem unused_ground (hM : M ⊆ H \ allRows C (core V H A) k)
    (hm : IsMatching M) (hcard : #M = k*t - #(core V H A)) :
    ∃ C' ⊆ C, ∃ W ⊆ core V H A, #C' = t-#M ∧ #W = k*(t-#M) ∧
      Disjoint (C'.image Sum.inl ∪ W.image Sum.inr) (M.biUnion id) := by
  let T := M.biUnion id
  let U := core V H A
  let C' := C.filter fun i => Sum.inl i ∉ T
  let U' := U.filter fun v => Sum.inr v ∉ T
  have hs : M ⊆ allRows C V k := (hM.trans sdiff_subset).trans b.ground
  have hc : #C' = t-#M := by
    rw [show C' = _ from rfl, unused_card _ _ Sum.inl_injective]
    exact (remaining_sizes (disjoint_ground C V)
      ((card_image_of_injective _ Sum.inl_injective).trans b.colors)
      (b.large.trans_eq (b.vertices.symm.trans (card_image_of_injective _ Sum.inr_injective).symm))
      hm (allRows_uniform.mono hs) (fun e he => one_color _ (hs he))).2.1
  have hlim : #(T ∩ U.image Sum.inr) ≤ #M*(k-1) := by
    unfold T
    rw [biUnion_inter]
    refine card_biUnion_le.trans ?_
    have hx (e) (he : e ∈ M) : #(e ∩ U.image Sum.inr) ≤ k-1 :=
      exterior_uses (hs he) (mem_sdiff.mp (hM he)).2
    exact (sum_le_sum hx).trans_eq (by simp)
  have hu : k*(t-#M) ≤ #U' := by
    unfold U'
    rw [unused_card _ _ Sum.inr_injective, card_sdiff, card_image_of_injective _ Sum.inr_injective,
      Nat.mul_sub]
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm _ k] at hlim
    have hk := Nat.le_mul_of_pos_left (#M) b.rank
    change #M = k*t - #U at hcard
    omega
  obtain ⟨W, hw, hW⟩ := exists_subset_card_eq hu
  refine ⟨C', filter_subset _ _, W, hw.trans (filter_subset _ _), hc, hW, disjoint_left.mpr ?_⟩
  intro x hx hT
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2 hT
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (hw hv)).2 hT

theorem residual_defects (hc : C' ⊆ C) (hu : U ⊆ core V H A) :
    #(allRows C' U k \ H) ≤ #(allRows C Q k \ H) + m * n.choose k := by
  let P := allRows C' U k \ H
  let G := allRows C Q k \ H
  let X := (core V H A \ Q).image (Sum.inr : α → ι ⊕ α)
  have hhit : ∀ e ∈ P \ G, ∃ x ∈ e, x ∈ X := by
    intro e he
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    obtain ⟨he, hH⟩ := mem_sdiff.mp he
    obtain ⟨v, hv, hv'⟩ := outside_hits (allRows_mono hc hu he)
      (show e ∉ allRows C Q k from fun h => hn (mem_sdiff.mpr ⟨h, hH⟩))
    exact ⟨.inr v, hv', mem_image_of_mem _ hv⟩
  have hsum : #(P \ G) ≤ m * n.choose k := by
    apply (card_le_sum_degrees_of_hitting_set hhit).trans
    have hsub : P \ G ⊆ allRows C V k :=
      sdiff_subset.trans (sdiff_subset.trans (allRows_mono hc (hu.trans core_subset)))
    have hdeg (x) (hx : x ∈ X) : degree (P \ G) x ≤ n.choose k := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact (degree_mono hsub).trans (allRows_degree_upper b.rank b.positive.2.2.2.2
        b.colors b.vertices b.large (mem_union_right _ (mem_image_of_mem _
          (core_subset (mem_sdiff.mp hv).1))))
    apply (sum_le_sum hdeg).trans
    rw [sum_const, smul_eq_mul, show #X = _ from card_image_of_injective _ Sum.inr_injective]
    exact Nat.mul_le_mul_right _ b.core_extra
  exact (card_le_card_sdiff_add_card (s := P) (t := G)).trans
    (by rw [add_comm]; exact Nat.add_le_add_left hsum _)

theorem residual_matching (hc : C' ⊆ C) (hu : U ⊆ core V H A)
    (hs : t-m ≤ #C') (hU : #U = k*#C') :
    ∃ P ⊆ allRows C' U k ∩ H, IsMatching P ∧ #P = #C' := by
  have hs' := b.size.trans hs
  have hsub : allRows C' U k ⊆ allRows C V k := allRows_mono hc (hu.trans core_subset)
  have hd (x) (hx : x ∈ C'.image Sum.inl ∪ U.image Sum.inr) :
      (#C')^k ≤ p * degree (allRows C' U k ∩ H) x := by
    have hxc := union_subset_union (image_mono _ hc) (image_mono _ hu) hx
    have hxt := union_subset_union Subset.rfl (image_mono _ core_subset) hxc
    have h1 := b.good_degrees hxc
    have h2 := b.degree_max hxt
    have h3 := degree_full_split b.ground x
    have h4 : degree (allRows C' U k \ H) x ≤ degree (allRows C V k \ H) x :=
      degree_mono (sdiff_subset_sdiff hsub Subset.rfl)
    have h5 := degree_split (allRows C' U k) H x
    have h6 := b.separation.trans (allRows_degree_lower b.rank b.positive.2.2.2.1 hs
      ((Nat.mul_le_mul_left k hs).trans_eq hU.symm) hx)
    exact ((Nat.pow_le_pow_left ((card_le_card hc).trans_eq b.colors) k).trans b.scale).trans
      (Nat.mul_le_mul_left _ (by omega))
  exact dense_completion b.rank b.positive.2.2.1 hs' (disjoint_ground C' U)
    (card_image_of_injective _ Sum.inl_injective)
    (hU.symm.trans (card_image_of_injective _ Sum.inr_injective).symm).le
    (((card_image_of_injective _ Sum.inr_injective).trans hU).le.trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    (fun e he => allRows_ground _ (mem_inter.mp he).1) (allRows_uniform.mono inter_subset_left)
    (fun e he => one_color _ (mem_inter.mp he).1) (allRows_full H)
    (allRows_uniform.mono sdiff_subset)
    (((Nat.mul_le_mul_left _ (b.residual_defects hc hu)).trans b.completion).trans
      (Nat.pow_le_pow_left hs _)) hd

theorem matching : ∃ P ⊆ H, IsMatching P ∧ #P = t := by
  obtain ⟨M, hM, hm, he⟩ := b.exterior_matching
  obtain ⟨C', hc, W, hw, hcard, hW, hav⟩ := b.unused_ground hM hm he
  have hmc : #M ≤ m := by have := b.core_large; omega
  obtain ⟨P, hp, hpair, hsize⟩ := b.residual_matching hc hw (by omega) (by rw [hcard]; exact hW)
  have hmh := hM.trans sdiff_subset
  have hne (e) (hem : e ∈ M) : e.Nonempty :=
    card_pos.mp (by rw [allRows_uniform _ (b.ground (hmh hem))]; omega)
  obtain ⟨hmatch, htotal⟩ := join_matching hm hpair hne
    (fun f hf => hav.mono_left (allRows_ground f (mem_inter.mp (hp hf)).1))
  have := b.positive
  exact ⟨M ∪ P, union_subset hmh (hp.trans inter_subset_right), hmatch, by omega⟩

end CliqueInput

end FixK
