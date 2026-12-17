module

public import FixK.CliqueBasic

/-!
# A core selected by full degrees

Use a single threshold A for all vertex degrees. If twice A is at least
the number of ordinary k-sets, every vertex below the threshold has low
degree and every vertex above it has few missing incident edges. This
avoids changing the definition of a link when the core changes.
-/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- Finite numerical hypotheses for the local clique argument.
The reference clique has `k*t-1` vertices. The allowance `m` is the
maximum number of rows removed before dense completion. -/
structure CliqueInput (C : Finset ι) (V Q : Finset α) (H : Finset (Finset (ι ⊕ α)))
    (k t n m A β p : ℕ) : Prop where
  rank : 1 ≤ k
  size : 4*(k+1) ≤ t-m
  colors : #C = t
  vertices : #V = n
  large : k*t ≤ n
  reference : #Q = k*t-1
  subset : Q ⊆ V
  ground : H ⊆ allRows C V k
  rows : ∀ i ∈ C, (k*t-1).choose k < degree H (.inl i)
  half : n.choose k ≤ 2*A
  separation : A + β ≤ (k*(t-m)).choose k
  buffer : β ≤ A
  rounding : (k+1)^2 * m * (n+t)^(k-1) ≤ β
  scale : t^k ≤ p * β
  missing : (k+1)*#(allRows C Q k \ H) < m * β
  outside : (k+1)*#(H \ allRows C Q k) < m * β
  completion : denseConstant k p * (#(allRows C Q k \ H) + m * n.choose k) ≤ (t-m)^(k+1)

namespace CliqueInput

variable {C : Finset ι} {V Q : Finset α} {H : Finset (Finset (ι ⊕ α))}
  {k t n m A β p : ℕ} (b : CliqueInput C V Q H k t n m A β p)

def core (V : Finset α) (H : Finset (Finset (ι ⊕ α))) (A : ℕ) :=
  V.filter fun v => A ≤ degree H (.inr v)

theorem core_subset : core V H A ⊆ V := filter_subset _ _

include b

theorem positive : 0 < m ∧ 0 < β ∧ 0 < p ∧ 0 < t-m ∧ 0 < t := by
  have h := b.missing
  have hs := b.size
  have htm : 0 < t-m := by omega
  have ht : 0 < t := by omega
  have hs' : 0 < p * β := lt_of_lt_of_le (by positivity) b.scale
  exact ⟨Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h),
    Nat.pos_of_mul_pos_left hs', Nat.pos_of_mul_pos_right hs', htm, ht⟩

theorem reference_large : k*(t-m) ≤ #Q := by
  have := b.positive
  have hk := b.rank
  rw [b.reference, Nat.mul_sub]
  have : 0 < k*m := Nat.mul_pos hk this.1
  omega

theorem core_large : k*t ≤ #(core V H A) + m := by
  let D := allRows C Q k \ H
  have hd : IsUniform (k+1) D := allRows_uniform.mono sdiff_subset
  have hhigh (v) (hv : v ∈ Q \ core V H A) : β ≤ degree D (.inr v) := by
    obtain ⟨hq, he⟩ := mem_sdiff.mp hv
    have hlow : degree H (.inr v) < A := lt_of_not_ge
      fun h => he (mem_filter.mpr ⟨b.subset hq, h⟩)
    have hz := b.separation.trans (allRows_degree_lower b.rank b.positive.2.2.2.1
      ((Nat.sub_le t m).trans_eq b.colors.symm) b.reference_large
      (mem_union_right _ (mem_image_of_mem Sum.inr hq)))
    have hi : degree (allRows C Q k ∩ H) (.inr v) ≤ degree H (.inr v) :=
      degree_mono inter_subset_right
    have hs := degree_split (allRows C Q k) H (.inr v)
    unfold D
    omega
  let X := (Q \ core V H A).image (Sum.inr : α → ι ⊕ α)
  have hb := b.positive.2.1
  have hX : {x ∈ X | β-1 < degree D x} = X := by
    apply filter_true_of_mem
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    have := hhigh v hv
    omega
  have hh := (high_degree_count X hd (β-1)).trans_lt b.missing
  rw [hX, Nat.sub_add_cancel hb, show #X = #(Q \ core V H A) from
    card_image_of_injective _ Sum.inr_injective] at hh
  have hlt := lt_of_mul_lt_mul_right hh (Nat.zero_le _)
  have href := b.reference
  have hq := card_le_card_sdiff_add_card (s := Q) (t := core V H A)
  omega

theorem core_extra : #(core V H A \ Q) ≤ m := by
  let D := H \ allRows C Q k
  have hd : IsUniform (k+1) D := allRows_uniform.mono (sdiff_subset.trans b.ground)
  let X := (core V H A \ Q).image (Sum.inr : α → ι ⊕ α)
  have hb := b.positive.2.1
  have hX : {x ∈ X | β-1 < degree D x} = X := by
    apply filter_true_of_mem
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨he, hq⟩ := mem_sdiff.mp hv
    have hle : β ≤ degree H (.inr v) := b.buffer.trans (mem_filter.mp he).2
    refine (Nat.sub_lt hb (by decide : 0 < 1)).trans_le (hle.trans ?_)
    apply card_le_card
    intro e hem
    obtain ⟨he, hv⟩ := mem_filter.mp hem
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, fun hf => ?_⟩, hv⟩
    have hmem := allRows_ground _ hf hv
    exact hq (by simpa using hmem)
  have hh := (high_degree_count X hd (β-1)).trans_lt b.outside
  rw [hX, Nat.sub_add_cancel hb, show #X = #(core V H A \ Q) from
    card_image_of_injective _ Sum.inr_injective] at hh
  exact (lt_of_mul_lt_mul_right hh (Nat.zero_le _)).le

theorem degree_max {x : ι ⊕ α} (hx : x ∈ C.image Sum.inl ∪ V.image Sum.inr) :
    degree (allRows C V k) x ≤ 2*A :=
  (allRows_degree_upper b.rank b.positive.2.2.2.2 b.colors b.vertices b.large hx).trans b.half

theorem good_degrees {x : ι ⊕ α}
    (hx : x ∈ C.image Sum.inl ∪ (core V H A).image Sum.inr) : A ≤ degree H x := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hs := (b.rows i hi).le
    rw [← b.reference] at hs
    exact (Nat.le_add_right A β).trans (b.separation.trans
      ((Nat.choose_le_choose _ b.reference_large).trans hs))
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hv).2

theorem exterior_degree {x : ι ⊕ α} (hx : x ∈ C.image Sum.inl ∪ V.image Sum.inr) :
    degree (H \ allRows C (core V H A) k) x ≤ A := by
  by_cases hx' : x ∈ C.image Sum.inl ∪ (core V H A).image Sum.inr
  · have hcore : k*(t-m) ≤ #(core V H A) := by
      rw [Nat.mul_sub]
      have h := Nat.le_mul_of_pos_left m b.rank
      have := b.core_large
      omega
    have hb := b.separation.trans (allRows_degree_lower b.rank b.positive.2.2.2.1
      ((Nat.sub_le t m).trans_eq b.colors.symm) hcore hx')
    let T := allRows C (core V H A) k
    have hl : T ⊆ allRows C V k := allRows_mono Subset.rfl core_subset
    have hh := degree_full_split hl x
    have he := b.degree_max hx
    have hu : degree (H \ T) x ≤ degree (allRows C V k \ T) x :=
      degree_mono (sdiff_subset_sdiff b.ground Subset.rfl)
    unfold T at *
    omega
  · refine (degree_mono sdiff_subset).trans ?_
    rcases mem_union.mp hx with h | h
    · exact (hx' (mem_union_left _ h)).elim
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    exact le_of_not_ge (fun h => hx' (mem_union_right _
      (mem_image_of_mem _ (mem_filter.mpr ⟨hv, h⟩))))

end CliqueInput

end FixK
