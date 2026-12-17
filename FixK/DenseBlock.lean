module

public import FixK.DenseGrid

/-!
# A perfect matching with small missing degrees

Colors are vertices of a distinguished set. Put them in the first column
of an arbitrary rectangular array and fill all other columns with ordinary
vertices. Every transversal uses exactly one color.
-/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK

variable {α : Type*} [DecidableEq α] {C V : Finset α}
  {H D : Finset (Finset α)} {k s B : ℕ}

/-- All admissible edges belong to the family or its prescribed set of defects. -/
def CompleteOutside (C V : Finset α) (k : ℕ) (H D : Finset (Finset α)) : Prop :=
  ∀ e ⊆ C ∪ V, #e = k+1 → #(e ∩ C) = 1 → e ∈ H ∨ e ∈ D

omit [DecidableEq α] in
private theorem array (hCV : Disjoint C V) (hC : #C = s) (hV : #V = k*s) :
    ∃ P : Fin (k+1) → Fin s → α,
      (∀ i j x y, P i x = P j y → i = j ∧ x = y) ∧
      (∀ x, P 0 x ∈ C) ∧ ∀ (i : Fin k) x, P i.succ x ∈ V := by
  let c := (equivFinOfCardEq hC).symm
  let e : Fin k × Fin s ≃ ↥V := Fintype.equivOfCardEq (by simp [hV])
  let P : Fin (k+1) → Fin s → α := Fin.cons (fun x => (c x).val) (fun i x => (e (i, x)).val)
  have h0 (x) : P 0 x ∈ C := (c x).property
  have hs (i : Fin k) (x) : P i.succ x ∈ V := (e (i,x)).property
  refine ⟨P, ?_, h0, hs⟩
  intro i j x y he
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact ⟨rfl, c.injective (Subtype.ext he)⟩
    | succ j => exact (disjoint_left.mp hCV (h0 x) (he.symm ▸ hs j y)).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (disjoint_left.mp hCV (h0 y) (he ▸ hs i x)).elim
    | succ j =>
      have heq : (i, x) = (j, y) := e.injective (Subtype.ext he)
      exact ⟨congrArg Fin.succ (congrArg Prod.fst heq), congrArg Prod.snd heq⟩

/-- The near-complete case. The bound `B` is on the number of missing edges
through any one color or ordinary vertex. -/
theorem dense_block (hCV : Disjoint C V) (hC : #C = s) (hV : #V = k*s)
    (hfull : CompleteOutside C V k H D)
    (hdeg : ∀ x ∈ C ∪ V, degree D x ≤ B)
    (hsize : (k+1)*B < (s-1).descFactorial k) :
    ∃ M ⊆ H, IsMatching M ∧ #M = s := by
  classical
  obtain ⟨P, hinj, h0, hs⟩ := array hCV hC hV
  let E (x : Fin (k+1) → Fin s) := univ.image fun i => P i (x i)
  have he (x : Fin (k+1) → Fin s) (i) : P i (x i) ∈ E x := mem_image_of_mem _ (mem_univ i)
  have hem {x i a} (h : P i a ∈ E x) : a = x i := by
    obtain ⟨j, -, h⟩ := mem_image.mp h
    obtain ⟨rfl, ha⟩ := hinj _ _ _ _ h
    exact ha.symm
  have hi : Function.Injective E := by
    intro x y h
    exact funext fun i => hem (h ▸ he x i)
  have hp (i : Fin (k+1)) (a : Fin s) : P i a ∈ C ∪ V := by
    cases i using Fin.cases with
    | zero => exact mem_union_left _ (h0 a)
    | succ i => exact mem_union_right _ (hs i a)
  have hmiss (x) : E x ∉ H → E x ∈ D := by
    apply Or.resolve_left (hfull (E x) ?_ ?_ ?_)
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
  have hdef (i : Fin (k+1)) (a : Fin s) :
      #{x : Fin (k+1) → Fin s | x i = a ∧ E x ∉ H} ≤ B := by
    apply le_trans _ (hdeg _ (hp i a))
    unfold degree
    apply card_le_card_of_injOn E _ hi.injOn
    intro x hx
    obtain ⟨-, hxa, hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hmiss _ hx, hxa ▸ he x i⟩
  obtain ⟨f, hf, hgood⟩ := Grid.transversal_matching (fun x => E x ∈ H) B hdef hsize
  have hfi : Function.Injective f := fun _ _ h => hf 0 (congrFun h 0)
  refine ⟨univ.image (fun i => E (f i)), image_subset_iff.mpr (fun i _ => hgood i), ?_,
    (card_image_of_injective _ (hi.comp hfi)).trans (card_fin _)⟩
  intro A hA B hB hne
  obtain ⟨a, -, rfl⟩ := mem_image.mp hA
  obtain ⟨b, -, rfl⟩ := mem_image.mp hB
  apply disjoint_left.mpr
  intro v hva hvb
  obtain ⟨i, -, rfl⟩ := mem_image.mp hva
  exact hne (congrArg (fun i => E (f i)) (hf i (hem hvb)))

end FixK
