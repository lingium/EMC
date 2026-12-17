module

public import SharpTailMatching.Matching.Sparse

/-!
# An edge bound from one augmentation

When a vertex has degree greater than the product of the codegree bound
and the size of a matching's union, the matching can be extended through
that vertex. Deleting such vertices inductively gives a coefficient of one
in the quadratic error term.
-/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK

variable {α : Type*} [DecidableEq α] {V : Finset α} {H : Finset (Finset α)}
  {r q Δ D : ℕ}

/-- The bound only concerns distinct vertices of the ground set. -/
def CodegreesAtMost (V : Finset α) (H : Finset (Finset α)) (D : ℕ) : Prop :=
  ∀ v ∈ V, ∀ w ∈ V, v ≠ w → #{e ∈ H | v ∈ e ∧ w ∈ e} ≤ D

theorem CodegreesAtMost.mono {G : Finset (Finset α)}
    (hc : CodegreesAtMost V H D) (h : G ⊆ H) : CodegreesAtMost V G D :=
  fun v hv w hw hne => (card_le_card (filter_subset_filter _ h)).trans (hc v hv w hw hne)

/-- A link with more than `#T * D` edges has a member avoiding `T`. -/
theorem link_avoids (hc : CodegreesAtMost V H D) {v : α} (hv : v ∈ V)
    {T : Finset α} (hT : T ⊆ V) (hvt : v ∉ T) (hlarge : #T * D < degree H v) :
    ∃ e ∈ H, v ∈ e ∧ Disjoint e T := by
  by_contra! h
  have hhit : ∀ e ∈ H.filter (fun e => v ∈ e), ∃ w ∈ e, w ∈ T := by
    intro e he
    obtain ⟨hem, hv⟩ := mem_filter.mp he
    exact not_disjoint_iff.mp (h e hem hv)
  apply hlarge.not_ge
  apply (card_le_sum_degrees_of_hitting_set hhit).trans
  calc
    _ ≤ ∑ _w ∈ T, D := by
      apply sum_le_sum
      intro w hw
      simpa only [degree, filter_filter] using hc v hv w (hT hw) (ne_of_mem_of_not_mem hw hvt).symm
    _ = #T * D := by simp

/-- The augmented edge witnesses a drop in the matching bound upon deletion. -/
theorem lower_matching_bound (hV : IsOn V H) (hu : IsUniform r H)
    (hc : CodegreesAtMost V H D) (hν : MatchingNumberAtMost (q+1) H)
    {v : α} (hv : v ∈ V) (hlarge : r*(q+1)*D < degree H v) :
    MatchingNumberAtMost q (deleteVertex H v) := by
  intro M hM hm
  have hsub : M ⊆ H := hM.trans (filter_subset _ _)
  have hvM : v ∉ M.biUnion id := by
    intro h
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp h
    exact (mem_filter.mp (hM he)).2 hve
  have hs : M.biUnion id ⊆ V := biUnion_subset.mpr fun e he => hV e (hsub he)
  have hb : #(M.biUnion id) * D < degree H v := by
    rw [hm.card_biUnion (hu.mono hsub)]
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hν M hsub hm))) hlarge
  obtain ⟨e, he, hve, hd⟩ := link_avoids hc hv hs hvM hb
  have heM : e ∉ M := fun hem => hvM (mem_biUnion.mpr ⟨e, hem, hve⟩)
  have hpair : ∀ f ∈ M, Disjoint e f :=
    fun f hf => hd.mono_right (subset_biUnion_of_mem id hf)
  have hh := hν (insert e M) (insert_subset he hsub) (hm.insert hpair)
  rw [card_insert_of_notMem heM] at hh
  exact Nat.le_of_succ_le_succ hh

/-- A strengthened form of the one-augmentation estimate, valid for any
upper bound `q` on the matching number. -/
theorem augmentation_bound (hr : 0 < r) (hV : IsOn V H) (hu : IsUniform r H)
    (hν : MatchingNumberAtMost q H) (hΔ : ∀ v ∈ V, degree H v ≤ Δ)
    (hc : CodegreesAtMost V H D) :
    #H ≤ q*Δ + r^2*q^2*D := by
  induction q generalizing H with
  | zero =>
    by_contra! h
    obtain ⟨v, hv, hv'⟩ := exists_degree_gt_of_card_gt hr hV hu hν
      (D := Δ) (by simpa using h)
    exact hv'.not_ge (hΔ v hv)
  | succ q ih =>
    by_cases hlo : #H ≤ r*(q+1)*(r*(q+1)*D)
    · apply hlo.trans
      rw [show r*(q+1)*(r*(q+1)*D) = r^2*(q+1)^2*D by ring]
      exact Nat.le_add_left _ _
    obtain ⟨v, hv, hlarge⟩ := exists_degree_gt_of_card_gt hr hV hu hν (lt_of_not_ge hlo)
    have hs : deleteVertex H v ⊆ H := filter_subset _ _
    have hdel := ih (H := deleteVertex H v) (fun e he => hV e (hs he)) (hu.mono hs)
      (lower_matching_bound hV hu hc hν hv hlarge)
      (fun w hw => (card_le_card (filter_subset_filter _ hs)).trans (hΔ w hw)) (hc.mono hs)
    rw [← degree_add_card_deleteVertex H v]
    refine (Nat.add_le_add (hΔ v hv) hdel).trans ?_
    rw [← Nat.add_assoc, Nat.add_comm Δ, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_succ q) 2))) _

end FixK
