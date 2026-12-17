module

public import Common.Blocks
public import Mathlib.Data.Fintype.Option
public import Common.Reduction

/-! The exact star deficit budget and lower bounds on the number of tail edges. -/

@[expose] public section

open Finset

namespace LargeKT

variable {n k t : ℕ} {H V B : Edge} {F : Family}

def tail (n k : ℕ) (H : Edge) (F : Family) :=
  ((range n \ H).powersetCard k) ∩ F

/-- A link defined on a fixed ground V. Its restriction to any W ⊆ V uses
the same indicator function. -/
def pureLink (V : Edge) (k : ℕ) (F : Family) (i : ℕ) : Family :=
  (V.powersetCard (k - 1)).filter (fun E => insert i E ∈ F)

def missingLink (V : Edge) (k : ℕ) (F : Family) (i : ℕ) : Family :=
  (V.powersetCard (k - 1)).filter fun A => insert i A ∉ F

def deficit (V H : Edge) (k : ℕ) (F : Family) : ℕ :=
  ∑ i : H, #(missingLink V k F i)

theorem tail_ground_card (hH : H ⊆ range n) : #(range n \ H) = n - #H := by
  rw [card_sdiff_of_subset hH, card_range]

private theorem head_avoided {i : ℕ} (hi : i ∈ H) (hb : B ⊆ range n \ H) : i ∉ B :=
  fun h => (mem_sdiff.mp (hb h)).2 hi

/-- Distinct missing one-head edges have distinct encodings by their head and tail block. -/
theorem count_missing_links (hk : 1 ≤ k) (hH : H ⊆ range n) :
    deficit (range n \ H) H k F ≤
      #(slice n k \ ((range n \ H).powersetCard k ∪ F)) := by
  let V := range n \ H
  let p : H → Family := fun i => missingLink V k F i
  let rows := univ.sigma (α := fun _ : H => Edge) p
  let f : (Σ _ : H, Edge) → Edge := fun q => insert q.fst.val q.snd
  have hrow {q : Σ _ : H, Edge} (hq : q ∈ rows) :
      q.snd ⊆ V ∧ #q.snd = k - 1 ∧ f q ∉ F := by
    obtain ⟨h1, h2⟩ := mem_filter.mp (mem_sigma.mp hq).2
    exact ⟨(mem_powersetCard.mp h1).1, (mem_powersetCard.mp h1).2, h2⟩
  have hinj : Set.InjOn f ↑rows := by
    rintro ⟨i, A⟩ ha ⟨j, D⟩ hd he
    have ha' : A ⊆ V := (hrow ha).1
    have hd' : D ⊆ V := (hrow hd).1
    change insert i.val A = insert j.val D at he
    have hij : i = j := by
      have hh : i.val ∈ insert j.val D := he ▸ (mem_insert_self ..)
      exact Subtype.ext ((mem_insert.mp hh).resolve_right (head_avoided i.property hd'))
    subst j
    have had := congrArg (fun X : Edge => X.erase i.val) he
    rw [erase_insert (head_avoided i.property ha'), erase_insert (head_avoided i.property hd')] at had
    rw [had]
  change (∑ i, #(p i)) ≤ _
  rw [← card_sigma (σ := fun _ : H => Edge)]
  apply card_le_card_of_injOn f _ hinj
  intro q hq
  obtain ⟨hs, hcard, hmiss⟩ := hrow hq
  have hi := q.fst.property
  refine mem_sdiff.mpr ⟨mem_slice.mpr ⟨insert_subset (hH hi)
    (hs.trans (sdiff_subset ..)), ?_⟩, ?_⟩
  · exact (card_insert_of_notMem (head_avoided hi hs)).trans
      (by rw [hcard, Nat.sub_add_cancel hk])
  · intro h
    have hv := (mem_powersetCard.mp ((mem_union.mp h).resolve_right hmiss)).1
    exact head_avoided hi hv (mem_insert_self ..)

theorem star_budget (hk : 1 ≤ k) (hf : F ⊆ slice n k) (hH : H ⊆ range n) :
    #F + deficit (range n \ H) H k F ≤
      (n.choose k - (n - #H).choose k) + #(tail n k H F) := by
  have h := count_missing_links (F := F) hk hH
  have hv : (range n \ H).powersetCard k ⊆ slice n k :=
    powersetCard_mono (sdiff_subset ..)
  have hu := card_sdiff_add_card_eq_card (union_subset hv hf)
  have he := card_union_add_card_inter ((range n \ H).powersetCard k) F
  rw [card_slice] at hu
  rw [card_powersetCard, tail_ground_card hH] at he
  unfold tail
  omega

/-- For t old heads the extra budget is exactly one full link. -/
theorem exact_star_deficit_budget (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hf : F ⊆ slice n k) (hH : H ⊆ range n) (hh : #H = t)
    (hex : star n k t < #F) :
    deficit (range n \ H) H k F < #(tail n k H F) + (n - t).choose (k - 1) := by
  have h := star_budget hk hf hH
  have htn := card_le_card hH
  rw [card_range, hh] at htn
  rw [hh] at h
  rw [star, show n - (t - 1) = n - t + 1 by omega, pascal _ hk] at hex
  have hle := Nat.choose_le_choose k (Nat.sub_le n t)
  omega

/-- With t - 1 heads no full link can be charged. -/
theorem strict_star_budget (hk : 1 ≤ k)
    (hf : F ⊆ slice n k) (hH : H ⊆ range n) (hh : #H = t - 1)
    (hex : star n k t < #F) :
    deficit (range n \ H) H k F < #(tail n k H F) := by
  have h := star_budget hk hf hH
  rw [hh] at h
  unfold star at hex
  omega

theorem matching_of_rows {ι : Type} [Fintype ι] (ht : Fintype.card ι = t)
    (A : ι → Edge) (ha : ∀ i, A i ∈ F) (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    HasMatching F t := by
  let e := (Fintype.equivFinOfCardEq ht).symm
  exact ⟨fun i => A (e i), fun i => ha _, fun _ _ h => hd (e.injective.ne h)⟩

theorem adjoin_matching {ι : Type} [Fintype ι] (ht : Fintype.card ι + 1 = t) (hb : B ∈ F)
    (A : ι → Edge) (ha : ∀ i, A i ∈ F) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hb' : ∀ i, Disjoint B (A i)) : HasMatching F t := by
  apply matching_of_rows (ι := Option ι) (by simpa) (fun i => i.elim B A)
  · rintro (_ | i)
    · exact hb
    · exact ha _
  · rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact hb' _
    · exact (hb' _).symm
    · exact hd (fun e => h (congrArg some e))

/-- Every matching of the prescribed links is also a matching of actual edges. -/
theorem linked_disjoint {W : Edge} (hw : W ⊆ range n \ H) {A : H → Edge}
    (ha : ∀ i, A i ⊆ W) (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    Pairwise (fun i j => Disjoint (insert i.val (A i)) (insert j.val (A j))) := by
  intro i j hij
  rw [disjoint_insert_left, disjoint_insert_right]
  exact ⟨fun h => hij (Subtype.ext ((mem_insert.mp h).resolve_right
    (head_avoided i.property ((ha j).trans hw)))),
    head_avoided j.property ((ha i).trans hw), hd hij⟩

/-- Lower bound on missing pure links by blocking all disjoint choices on W. -/
theorem link_blocking {W : Edge} (hw : W ⊆ range n \ H)
    (hsize : (k - 1) * #H ≤ #W)
    (h : ∀ A : H → Edge, (∀ i, A i ⊆ W) →
      Pairwise (fun i j => Disjoint (insert i.val (A i)) (insert j.val (A j))) →
      (∀ i, insert i.val (A i) ∈ F) → False) :
    (#W).choose (k - 1) ≤ deficit (range n \ H) H k F := by
  apply blocking_families (ι := H) (Q := W) (by simpa)
    (fun i => missingLink (range n \ H) k F i)
  intro A ha hd
  have ha' := fun i => (mem_powersetCard.mp (ha i)).1
  by_contra! hc
  apply h A ha' (linked_disjoint hw ha' hd)
  intro i
  by_contra he
  exact hc i (mem_filter.mpr ⟨powersetCard_mono hw (ha i), he⟩)

/-- Strict star excess forces an actual edge avoiding any t prescribed vertices. -/
theorem tail_nonempty (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : k * t ≤ n)
    (hf : F ⊆ slice n k) (hfree : ¬ HasMatching F t)
    (hH : H ⊆ range n) (hh : #H = t) (hex : star n k t < #F) :
    (tail n k H F).Nonempty := by
  have hsize : (k - 1) * #H ≤ #(range n \ H) := by
    rw [tail_ground_card hH, hh, Nat.sub_mul, Nat.one_mul]
    omega
  have hl := link_blocking (F := F) (n := n) (H := H) (Subset.refl _) hsize
    (fun A _ hd ha => hfree (matching_of_rows (by simpa using hh) _ ha hd))
  rw [tail_ground_card hH, hh] at hl
  have he := exact_star_deficit_budget hk ht hf hH hh hex
  exact card_pos.mp (by omega)

/-- Use one tail edge as an anchor. The remaining disjoint blocks avoid this edge,
so the number of missing links is at least the size of the smaller slice. -/
theorem anchored_tail_bound (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : k * t ≤ n)
    (hf : F ⊆ slice n k) (hfree : ¬ HasMatching F t)
    (hH : H ⊆ range n) (hh : #H = t - 1) (hex : star n k t < #F) :
    (n - (t - 1) - k).choose (k - 1) < #(tail n k H F) := by
  have hb := strict_star_budget hk hf hH hh hex
  obtain ⟨B, hB⟩ := card_pos.mp (Nat.zero_lt_of_lt hb)
  obtain ⟨hB', hfB⟩ := mem_inter.mp hB
  obtain ⟨hBV, hBk⟩ := mem_powersetCard.mp hB'
  let W := (range n \ H) \ B
  have hw : #W = n - (t - 1) - k := by
    unfold W
    rw [card_sdiff_of_subset hBV, hBk, tail_ground_card hH, hh]
  have hsize : (k - 1) * #H ≤ #W := by
    rw [hw, hh, Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
    omega
  have hl : (#W).choose (k - 1) ≤ deficit (range n \ H) H k F := by
    apply link_blocking (sdiff_subset ..) hsize
    intro A ha hd hmem
    apply hfree
    apply adjoin_matching (ι := H) (by rw [Fintype.card_coe, hh, Nat.sub_add_cancel ht])
      hfB _ hmem hd
    intro i
    exact disjoint_insert_right.mpr ⟨head_avoided i.property hBV,
      disjoint_right.mpr fun _ hx => (mem_sdiff.mp (ha i hx)).2⟩
  rw [hw] at hl
  exact hl.trans_lt hb

end LargeKT
