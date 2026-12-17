module

public import Common.Families

/-! The ordinary matching number and a change of finite vertex labels. -/

@[expose] public section

open Finset

namespace LargeKT

variable {α : Type*} [DecidableEq α] {V : Finset α} {F : Finset (Finset α)} {n k t : ℕ}

/-- The maximum size of a subfamily of pairwise disjoint edges.
The empty subfamily is admissible, including when F itself is empty. -/
noncomputable def matchingNumber (F : Finset (Finset α)) : ℕ := by
  classical
  exact (F.powerset.filter fun M : Finset (Finset α) => (M : Set (Finset α)).PairwiseDisjoint id).sup card

omit [DecidableEq α] in
theorem matchingNumber_lt_iff (ht : 0 < t) :
    matchingNumber F < t ↔ ∀ M ⊆ F,
      (M : Set (Finset α)).PairwiseDisjoint id → #M < t := by
  classical
  rw [matchingNumber, Finset.sup_lt_iff ht]
  simp only [mem_filter, mem_powerset, and_imp]

theorem matchingNumber_lt_iff_rows (ht : 0 < t) (hpos : ∀ E ∈ F, 0 < #E) :
    matchingNumber F < t ↔
      ¬ ∃ A : Fin t → Finset α, (∀ i, A i ∈ F) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) := by
  classical
  rw [matchingNumber_lt_iff ht]
  constructor
  · rintro h ⟨A, ha, hd⟩
    have hi : Function.Injective A := by
      intro i j he
      by_contra hne
      have h0 : Disjoint (A i) (A j) := hd hne
      rw [he, disjoint_self_iff_empty] at h0
      have hh := hpos _ (ha j)
      rw [h0, card_empty] at hh
      exact Nat.lt_irrefl 0 hh
    have hsub : univ.image A ⊆ F := image_subset_iff.mpr fun i _ => ha i
    have hpair : (↑(univ.image A) : Set (Finset α)).PairwiseDisjoint id := by
      intro E he D hd' hne
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      obtain ⟨j, _, rfl⟩ := mem_image.mp hd'
      exact hd (fun hij => hne (congrArg A hij))
    have hh := h _ hsub hpair
    rw [card_image_of_injective _ hi, card_fin] at hh
    exact Nat.lt_irrefl _ hh
  · intro h M hsub hpair
    by_contra! hle
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hle
    let e := (equivFinOfCardEq hc).symm
    apply h
    refine ⟨fun i => (e i).val, fun i => hsub (hT (e i).property), ?_⟩
    intro i j hij
    exact hpair (hT (e i).property) (hT (e j).property)
      (fun he => hij (e.injective (Subtype.ext he)))

theorem matchingNumber_lt_iff_no_matching {F : Family} (ht : 0 < t) (hk : 0 < k)
    (hf : F ⊆ slice n k) : matchingNumber F < t ↔ ¬ HasMatching F t :=
  matchingNumber_lt_iff_rows ht (fun E he => by rw [(mem_slice.mp (hf he)).2]; exact hk)

/-- The cardinality formulation is independent of the ambient vertex type. -/
theorem EMC.on_ground (h : EMC n k t) (ht : 0 < t) (hk : 0 < k) (hv : #V = n)
    (hf : F ⊆ V.powersetCard k) (hm : matchingNumber F < t) : #F ≤ bound n k t := by
  classical
  let e := equivFinOfCardEq hv
  let f := fun x => if hx : x ∈ V then (e ⟨x,hx⟩).val else 0
  have hfin : ∀ x ∈ V, f x < n := fun x hx => by
    rw [show f x = _ from dite_eq_left hx]; exact Fin.isLt _
  have hinj : Set.InjOn f V := by
    intro x hx y hy he
    simp only [f, dite_eq_left (show x ∈ V from hx), dite_eq_left (show y ∈ V from hy)] at he
    exact congrArg Subtype.val (e.injective (Fin.ext he))
  have hsub : ∀ E ∈ F, E ⊆ V := fun _ he => (mem_powersetCard.mp (hf he)).1
  have hmap : Set.InjOn (image f) F := by
    intro E hE D hD he
    exact Subset.antisymm
      ((image_subset_image_iff_of_injOn hinj (hsub E hE) (hsub D hD)).mp he.subset)
      ((image_subset_image_iff_of_injOn hinj (hsub D hD) (hsub E hE)).mp he.symm.subset)
  have hsize : ∀ E ∈ F, #E = k := fun _ he => (mem_powersetCard.mp (hf he)).2
  rw [← card_image_of_injOn hmap]
  apply h
  · intro E hE
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hE
    refine mem_slice.mpr ⟨?_, ?_⟩
    · exact image_subset_iff.mpr fun x hx => mem_range.mpr (hfin x (hsub A ha hx))
    · exact (card_image_of_injOn (hinj.mono (coe_subset.mpr (hsub A ha)))).trans (hsize A ha)
  · rintro ⟨A, ha, hd⟩
    apply (matchingNumber_lt_iff_rows ht (fun E he => by rw [hsize E he]; exact hk)).mp hm
    choose D hD heq using fun i => mem_image.mp (ha i)
    refine ⟨D, hD, ?_⟩
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    have h₁ : f x ∈ A i := by rw [← heq i]; exact mem_image_of_mem _ hi
    have h₂ : f x ∈ A j := by rw [← heq j]; exact mem_image_of_mem _ hj
    exact disjoint_left.mp (hd hij) h₁ h₂

end LargeKT
