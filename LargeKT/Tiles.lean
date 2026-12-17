module

public import LargeKT.MeshPower

/-! Two mirrored sequences of blocks on a polynomial mesh. -/

@[expose] public section

open Finset

namespace LargeKT.Bridge

noncomputable section

abbrev Index (m : ℕ) := Bool × Fin m

def half (M : ℕ) (b : Bool) := if b then M-M/2 else M/2

def outer (M : ℕ) (b : Bool) (x : ℕ) : Edge :=
  if b then range M \ range (M-x) else range x

def boundary (M m : ℕ) (b : Bool) (j : ℕ) := half M b * j^9 / m^9

def segment (M m : ℕ) (b : Bool) (j : ℕ) := outer M b (boundary M m b j)

def tiles (M : ℕ) {m : ℕ} (i : Index m) :=
  segment M m i.1 (i.2.val+1) \ segment M m i.1 i.2.val

def earlier {m : ℕ} (i : Index m) : Finset (Index m) :=
  univ.filter fun j => j.1 = i.1 ∧ j.2.val < i.2.val

variable {M m j x y : ℕ} {b : Bool}

theorem half_bounds (M : ℕ) (b : Bool) : M/2 ≤ half M b ∧ half M b ≤ M := by
  unfold half; split <;> omega

theorem outer_mono (M : ℕ) (b : Bool) (h : x ≤ y) : outer M b x ⊆ outer M b y := by
  cases b
  · exact range_mono h
  · exact sdiff_subset_sdiff (Subset.refl _) (range_mono (Nat.sub_le_sub_left h _))

theorem outer_card (b : Bool) (hx : x ≤ M) : #(outer M b x) = x := by
  cases b
  · exact card_range _
  · simp only [outer, ↓reduceIte, card_sdiff_of_subset (range_mono (Nat.sub_le M x)), card_range]
    omega

theorem boundary_mono (M m : ℕ) (b : Bool) (h : x ≤ y) :
    boundary M m b x ≤ boundary M m b y :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem boundary_last (hm : 0 < m) (M : ℕ) (b : Bool) :
    boundary M m b m = half M b := Nat.mul_div_cancel _ (by positivity)

theorem boundary_le (hm : 0 < m) (M : ℕ) (b : Bool) (h : j ≤ m) :
    boundary M m b j ≤ M :=
  (boundary_mono M m b h).trans ((boundary_last hm M b).le.trans (half_bounds M b).2)

theorem seg_mono (M m : ℕ) (b : Bool) (h : x ≤ y) :
    segment M m b x ⊆ segment M m b y := outer_mono _ _ (boundary_mono M m b h)

theorem tile_size (hm : 0 < m) (M : ℕ) (i : Index m) :
    #(tiles M i) = boundary M m i.1 (i.2.val+1) - boundary M m i.1 i.2.val := by
  rw [tiles, card_sdiff_of_subset (seg_mono M m i.1 (Nat.le_succ _)), segment, segment,
    outer_card _ (boundary_le hm _ _ i.2.isLt), outer_card _ (boundary_le hm _ _ i.2.isLt.le)]

theorem reach (hm : 0 < m) (M : ℕ) (b : Bool) (hx : x ≤ half M b) :
    ∃ j : Fin m, boundary M m b j.val ≤ x ∧ x ≤ boundary M m b (j.val+1) := by
  have h : ∃ j, x ≤ boundary M m b (j+1) :=
    ⟨m-1, by rw [Nat.sub_add_cancel hm, boundary_last hm]; exact hx⟩
  let j := Nat.find h
  have hj : j ≤ m-1 := Nat.find_min' h (by rw [Nat.sub_add_cancel hm, boundary_last hm]; exact hx)
  refine ⟨⟨j, by omega⟩, ?_, Nat.find_spec h⟩
  change boundary M m b j ≤ x
  by_cases hz : j = 0
  · simp [hz, boundary]
  have hl := Nat.find_min h (show j-1 < j by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hl
  exact (lt_of_not_ge hl).le

theorem segment_cover (M : ℕ) (_hm : 0 < m) (b : Bool) (hj : j ≤ m) :
    ({i : Index m | i.1 = b ∧ i.2.val < j} : Finset (Index m)).biUnion (tiles M) =
      segment M m b j := by
  induction j with
  | zero =>
    cases b <;> simp [segment, boundary, outer]
  | succ j ih =>
    let i : Index m := (b, ⟨j, hj⟩)
    have he : ({u : Index m | u.1 = b ∧ u.2.val < j+1} : Finset (Index m)) =
        insert i ({u : Index m | u.1 = b ∧ u.2.val < j} : Finset (Index m)) := by
      ext ⟨c,v⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, i, Prod.mk.injEq, Fin.ext_iff]
      grind
    rw [he, biUnion_insert, ih (by omega)]
    have hsub := seg_mono M m b (Nat.le_succ j)
    exact (union_comm ..).trans (union_sdiff_of_subset hsub)

theorem all_tiles (hm : 0 < m) (M : ℕ) :
    (univ : Finset (Index m)).biUnion (tiles M) = range M := by
  have he : (univ : Finset (Index m)) =
      ({i : Index m | i.1 = false ∧ i.2.val < m} : Finset (Index m)) ∪
      ({i : Index m | i.1 = true ∧ i.2.val < m} : Finset (Index m)) := by
    ext ⟨b,j⟩
    cases b <;> simp
  rw [he, union_biUnion, segment_cover M hm false le_rfl, segment_cover M hm true le_rfl,
    segment, segment, boundary_last hm, boundary_last hm]
  simp only [half, outer, Bool.false_eq_true, ↓reduceIte, Nat.sub_sub_self (show M/2 ≤ M by omega)]
  exact union_sdiff_of_subset (range_mono (by omega))

theorem tile_disjoint (hm : 0 < m) (M : ℕ) :
    Pairwise (fun i j : Index m => Disjoint (tiles M i) (tiles M j)) := by
  intro i j hij
  by_cases he : i.1 = j.1
  · have hne : i.2.val ≠ j.2.val := fun h => hij (Prod.ext he (Fin.ext h))
    unfold tiles
    rw [he]
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    obtain ⟨h3, h4⟩ := mem_sdiff.mp hy
    rcases lt_or_gt_of_ne hne with h | h
    · exact h4 (seg_mono M m _ (Nat.succ_le_of_lt h) h1)
    · exact h2 (seg_mono M m _ (Nat.succ_le_of_lt h) h3)
  have h (i : Index m) : tiles M i ⊆ outer M i.1 (half M i.1) :=
    (sdiff_subset ..).trans (outer_mono _ _ ((boundary_mono M m _ i.2.isLt).trans_eq
      (boundary_last hm ..)))
  refine Disjoint.mono (h i) (h j) ?_
  revert he
  cases i.1 <;> cases j.1 <;>
    simp [outer, half, Nat.sub_sub_self (show M/2 ≤ M by omega), disjoint_sdiff_self_left,
      disjoint_sdiff_self_right]

theorem earlier_eq (hm : 0 < m) (M : ℕ) (i : Index m) :
    (earlier i).biUnion (tiles M) = segment M m i.1 i.2.val :=
  segment_cover M hm _ i.2.isLt.le

theorem spans_tile (hm : 0 < m) (M : ℕ) (b : Bool) (hx : x ≤ half M b) :
    ∃ j : Fin m, (earlier (b,j)).biUnion (tiles M) ⊆ outer M b x ∧
      outer M b x ⊆ (earlier (b,j)).biUnion (tiles M) ∪ tiles M (b,j) := by
  obtain ⟨j, hj, hj'⟩ := reach hm M b hx
  refine ⟨j, ?_⟩
  rw [earlier_eq hm, tiles, union_sdiff_of_subset (seg_mono _ _ _ (Nat.le_succ _))]
  exact ⟨outer_mono M b hj, outer_mono M b hj'⟩

def mesh (M : ℕ) (hm : 0 < m) : Partition M (Index m) where
  blocks := tiles M
  prior := earlier
  rev := Prod.fst
  cover := all_tiles hm M
  disjoint := tile_disjoint hm M
  excluded i := by simp [earlier]
  spans j hj := by
    by_cases h : j ≤ M/2
    · obtain ⟨v, hv⟩ := spans_tile hm M false (x := j) h
      exact ⟨(false,v), hv⟩
    · obtain ⟨v, hv⟩ := spans_tile hm M true (x := M-j) (by unfold half; simp; omega)
      have he : outer M true (M-j) = window M j true := by simp [outer, window, Nat.sub_sub_self hj]
      rw [he] at hv
      exact ⟨(true,v), hv⟩

theorem earlier_sum {f : Index m → ℝ} (i : Index m) :
    ∑ j ∈ earlier i, f j =
      ∑ j ∈ range i.2.val, f (i.1, ⟨min j (m - 1), by have := i.2.isLt; omega⟩) := by
  refine sum_bij (fun j _ => j.2.val) ?_ ?_ ?_ ?_
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2.2
  · intro x hx y hy h
    exact Prod.ext ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm) (Fin.ext h)
  · intro j hj
    have hl := mem_range.mp hj
    exact ⟨(i.1, ⟨j, hl.trans i.2.isLt⟩), mem_filter.mpr ⟨mem_univ _, rfl, hl⟩, rfl⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := (mem_filter.mp hj).2
    apply congrArg f
    exact Prod.ext h1 (Fin.ext (min_eq_left (by omega)).symm)

theorem earlier_card (i : Index m) : #(earlier i) = i.2.val := by
  have h := earlier_sum (f := fun _ => 1) i
  simpa using h

end

end LargeKT.Bridge
