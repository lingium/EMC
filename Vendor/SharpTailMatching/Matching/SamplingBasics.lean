/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from HypergraphTuples and ReducedCover for Lean 4.36.
Only the finite sampling definitions and lemmas are needed here.
-/
module

public import SharpTailMatching.Matching.Sparse

@[expose] public section

namespace SharpTailMatching.Matching

variable {α : Type*} [DecidableEq α]

def tupleEdge {k : ℕ} (x : Fin k → α) : Finset α := Finset.univ.image x

theorem exists_tuple_of_card {k : ℕ} {e : Finset α} (he : e.card = k) :
    ∃ x : Fin k → α, Function.Injective x ∧ tupleEdge x = e := by
  classical
  let E : Fin k ≃ e := Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, he])
  let x : Fin k → α := fun r ↦ (E r).val
  refine ⟨x, ?_, ?_⟩
  · intro r s hrs
    exact E.injective (Subtype.ext hrs)
  · ext v
    constructor
    · intro hv
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
      exact (E r).property
    · intro hv
      refine Finset.mem_image.mpr ⟨E.symm ⟨v, hv⟩, Finset.mem_univ _, ?_⟩
      simp only [x, Equiv.apply_symm_apply]

noncomputable def uncoveredFamily (H : Finset (Finset α)) (w : α → ℝ) : Finset (Finset α) :=
  H.filter fun e ↦ (∑ v ∈ e, w v) < 1

theorem tuple_injective_of_uniform_member {k : ℕ} {H : Finset (Finset α)}
    (hu : IsUniform k H) {x : Fin k → α} (hx : tupleEdge x ∈ H) : Function.Injective x := by
  have hcard : (Finset.univ.image x).card = (Finset.univ : Finset (Fin k)).card := by
    simpa only [tupleEdge, Finset.card_univ, Fintype.card_fin] using hu (tupleEdge x) hx
  have hinj := Finset.card_image_iff.mp hcard
  exact fun r s hrs ↦ hinj (Finset.mem_univ _) (Finset.mem_univ _) hrs

end SharpTailMatching.Matching
