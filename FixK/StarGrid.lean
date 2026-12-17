module

public import FixK.Dense

/-! Completion by a transversal with prescribed colors and prescribed centers. -/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK.Star

variable {α : Type*} [DecidableEq α] {C H V : Finset α}
  {G D : Finset (Finset α)} {k s B : ℕ}

private theorem array (hk : 1 ≤ k) (hdis : Disjoint H V) (hC : Disjoint C (H ∪ V))
    (hc : #C = s) (hh : #H = s) (hv : #V = (k-1)*s) :
    ∃ P : Fin (k+1) → Fin s → α,
      (∀ i j x y, P i x = P j y → i = j ∧ x = y) ∧
      (∀ x, P 0 x ∈ C) ∧ (∀ (i : Fin k) x, P i.succ x ∈ H ∪ V) ∧
      ∀ x, P (Fin.succ ⟨0, hk⟩) x ∈ H := by
  obtain _ | r := k
  · omega
  let c := (equivFinOfCardEq hc).symm
  let h := (equivFinOfCardEq hh).symm
  let e : Fin r × Fin s ≃ ↥V := Fintype.equivOfCardEq (by simpa using hv.symm)
  let R : Fin (r+1) → Fin s → α := Fin.cons (fun x => (h x).val) (fun i x => (e (i,x)).val)
  let P : Fin (r+1+1) → Fin s → α := Fin.cons (fun x => (c x).val) R
  have h0 (x) : P 0 x ∈ C := (c x).property
  have h1 (x) : R 0 x ∈ H := (h x).property
  have h2 (i : Fin r) (x) : R i.succ x ∈ V := (e (i,x)).property
  have hs (i : Fin (r+1)) (x) : P i.succ x ∈ H ∪ V := by
    cases i using Fin.cases with
    | zero => exact mem_union_left _ (h1 x)
    | succ i => exact mem_union_right _ (h2 i x)
  have hi (i j : Fin (r+1)) (x y) (he : R i x = R j y) : i = j ∧ x = y := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ⟨rfl, h.injective (Subtype.ext he)⟩
      | succ j => exact (disjoint_left.mp hdis (h1 x) (he.symm ▸ h2 j y)).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (disjoint_left.mp hdis (h1 y) (he ▸ h2 i x)).elim
      | succ j =>
        have heq : (i,x) = (j,y) := e.injective (Subtype.ext he)
        exact ⟨congrArg Fin.succ (congrArg Prod.fst heq), congrArg Prod.snd heq⟩
  refine ⟨P, ?_, h0, hs, h1⟩
  intro i j x y he
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact ⟨rfl, c.injective (Subtype.ext he)⟩
    | succ j => exact (disjoint_left.mp hC (h0 x) (he.symm ▸ hs j y)).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (disjoint_left.mp hC (h0 y) (he ▸ hs i x)).elim
    | succ j => exact ⟨congrArg Fin.succ (hi i j x y he).1, (hi i j x y he).2⟩

theorem star_block (hk : 1 ≤ k) (hdis : Disjoint H V) (hCV : Disjoint C (H ∪ V))
    (hC : #C = s) (hH : #H = s) (hV : #V = (k-1)*s)
    (hfull : ∀ e ⊆ C ∪ (H ∪ V), #e = k+1 → #(e ∩ C) = 1 →
      ¬Disjoint e H → e ∈ G ∨ e ∈ D)
    (hdeg : ∀ x ∈ C ∪ (H ∪ V), degree D x ≤ B)
    (hsize : (k+1)*B < (s-1).descFactorial k) :
    ∃ M ⊆ G, IsMatching M ∧ #M = s ∧ IsOn (C ∪ (H ∪ V)) M := by
  classical
  obtain ⟨P, hinj, h0, hs, h1⟩ := array hk hdis hCV hC hH hV
  let E (x : Fin (k+1) → Fin s) := univ.image fun i => P i (x i)
  have he (x : Fin (k+1) → Fin s) (i) : P i (x i) ∈ E x := mem_image_of_mem _ (mem_univ i)
  have hem {x i a} (h : P i a ∈ E x) : a = x i := by
    obtain ⟨j, -, h⟩ := mem_image.mp h
    obtain ⟨rfl, ha⟩ := hinj _ _ _ _ h
    exact ha.symm
  have hi : Function.Injective E := by
    intro x y h
    exact funext fun i => hem (h ▸ he x i)
  have hp (i : Fin (k+1)) (a : Fin s) : P i a ∈ C ∪ (H ∪ V) := by
    cases i using Fin.cases with
    | zero => exact mem_union_left _ (h0 a)
    | succ i => exact mem_union_right _ (hs i a)
  have hmiss (x) : E x ∉ G → E x ∈ D := by
    apply Or.resolve_left (hfull (E x) ?_ ?_ ?_ ?_)
    · exact image_subset_iff.mpr fun i _ => hp i (x i)
    · unfold E
      rw [card_image_of_injective _ (show Function.Injective
        (fun i => P i (x i)) from fun _ _ h => (hinj _ _ _ _ h).1), card_fin]
    · have heq : E x ∩ C = {P 0 (x 0)} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨he x 0, h0 _⟩))
        intro a ha
        obtain ⟨he', ha⟩ := mem_inter.mp ha
        obtain ⟨i, -, rfl⟩ := mem_image.mp he'
        cases i using Fin.cases with
        | zero => exact mem_singleton_self _
        | succ i => exact (disjoint_left.mp hCV ha (hs i _)).elim
      rw [heq, card_singleton]
    · exact not_disjoint_iff.mpr ⟨_, he x (Fin.succ ⟨0,hk⟩), h1 _⟩
  have hdef (i : Fin (k+1)) (a : Fin s) :
      #{x : Fin (k+1) → Fin s | x i = a ∧ E x ∉ G} ≤ B := by
    apply le_trans _ (hdeg _ (hp i a))
    unfold degree
    apply card_le_card_of_injOn E _ hi.injOn
    intro x hx
    obtain ⟨-, hxa, hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hmiss _ hx, hxa ▸ he x i⟩
  obtain ⟨f, hf, hgood⟩ := Grid.transversal_matching (fun x => E x ∈ G) B hdef hsize
  have hfi : Function.Injective f := fun _ _ h => hf 0 (congrFun h 0)
  refine ⟨univ.image (fun i => E (f i)), image_subset_iff.mpr (fun i _ => hgood i), ?_,
    (card_image_of_injective _ (hi.comp hfi)).trans (card_fin _), ?_⟩
  case refine_2 =>
    intro e he
    obtain ⟨x, -, rfl⟩ := mem_image.mp he
    exact image_subset_iff.mpr fun i _ => hp i _
  intro A hA B hB hne
  obtain ⟨a, -, rfl⟩ := mem_image.mp hA
  obtain ⟨b, -, rfl⟩ := mem_image.mp hB
  apply disjoint_left.mpr
  intro v hva hvb
  obtain ⟨i, -, rfl⟩ := mem_image.mp hva
  exact hne (congrArg (fun i => E (f i)) (hf i (hem hvb)))

end FixK.Star
