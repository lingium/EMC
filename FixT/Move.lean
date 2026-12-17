module

public import FixT.MoveCount

/-!
# Repeated exchanges and prefix domination

We take every possible output of each legal exchange. The one-step density
loss telescopes, while every cut separating the two blocks gains exactly
one point per step. No independence between successive exchanges is needed.
-/

@[expose] public section

open Finset LargeKT

namespace FixT

variable {L R X Y : Edge} {n k t u d : ℕ}

/-- A sequence of d legal moves from R to L starting at Y. -/
inductive Moves (L R Y : Edge) : ℕ → Edge → Prop
  | start : Moves L R Y 0 Y
  | step {d : ℕ} {E : Edge} {i j : ℕ} (h : Moves L R Y d E)
      (hi : i ∈ L) (hj : j ∈ R) (hiE : i ∉ E) (hjE : j ∈ E) :
      Moves L R Y (d+1) (E.map (Equiv.swap j i).toEmbedding)

private theorem prefix_insert {i : ℕ} {E : Edge} (hi : i ∉ E) (r : ℕ) :
    #(insert i E ∩ range r) = #(E ∩ range r) + if i < r then 1 else 0 := by
  by_cases h : i < r
  · have he : insert i E ∩ range r = insert i (E ∩ range r) := by
      ext x
      simp only [mem_inter, mem_insert, mem_range]
      grind
    rw [he, card_insert_of_notMem (fun h' => hi (mem_inter.mp h').1), ite_eq_left h]
  · have he : insert i E ∩ range r = E ∩ range r := by
      ext x
      simp only [mem_inter, mem_insert, mem_range]
      grind
    rw [he, ite_eq_right h, add_zero]

private theorem prefix_exchange {i j : ℕ} {E : Edge} (hi : i ∉ E) (hj : j ∈ E) (r : ℕ) :
    #((E.map (Equiv.swap j i).toEmbedding) ∩ range r) + (if j < r then 1 else 0) =
      #(E ∩ range r) + (if i < r then 1 else 0) := by
  have he : E.map (Equiv.swap j i).toEmbedding = insert i (E.erase j) := by
    ext x
    simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def, mem_insert, mem_erase]
    split_ifs <;> grind
  have hr := prefix_insert (notMem_erase j E) r
  rw [insert_erase hj] at hr
  rw [he, prefix_insert (fun h => hi (mem_erase.mp h).2), hr, add_right_comm]

theorem Moves.prefix (h : Moves L R Y d X) (hlt : ∀ i ∈ L, ∀ j ∈ R, i < j) (r : ℕ) :
    #(Y ∩ range r) ≤ #(X ∩ range r) := by
  induction h with
  | start => exact le_rfl
  | step _ hi hj hiE hjE ih =>
    have := hlt _ hi _ hj
    have := prefix_exchange hiE hjE r
    split_ifs at this <;> omega

theorem Moves.crossing (h : Moves L R Y d X) (r : ℕ) (hl : L ⊆ range r)
    (hr : Disjoint R (range r)) : #(X ∩ range r) = #(Y ∩ range r) + d := by
  induction h with
  | start => rfl
  | step _ hi hj hiE hjE ih =>
    have he := prefix_exchange hiE hjE r
    rw [ite_eq_left (mem_range.mp (hl hi)),
      ite_eq_right (fun h => disjoint_left.mp hr hj (mem_range.mpr h))] at he
    omega

theorem Moves.outside (h : Moves L R Y d X) {x : ℕ} (hx : x ∉ L ∪ R) :
    x ∈ X ↔ x ∈ Y := by
  induction h with
  | start => exact Iff.rfl
  | step _ hi hj _ _ ih =>
    have hxi := (ne_of_mem_of_not_mem (mem_union_left R hi) hx).symm
    have hxj := (ne_of_mem_of_not_mem (mem_union_right L hj) hx).symm
    simpa only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxj hxi] using ih

/-- The slice family of all reachable outputs, including all choices of the source set. -/
noncomputable def moved (n k : ℕ) (L R : Edge) (d : ℕ) (G : Family) : Family := by
  classical
  exact (slice n k).filter fun X => ∃ Y ∈ G, Moves L R Y d X

@[simp] theorem mem_moved {G : Family} :
    X ∈ moved n k L R d G ↔ X ∈ slice n k ∧ ∃ Y ∈ G, Moves L R Y d X := by
  classical
  exact mem_filter

theorem moved_mass (hk : 2 ≤ k) (hn : 2*k ≤ n) (ht : n ≤ 2*t*k)
    (hu : 0 < u) (hL : L ⊆ range n) (hR : R ⊆ range n) (hl : #L = u) (hr : #R = u)
    (d : ℕ) (G : Family) (hg : G ⊆ slice n k) :
    mass (slice n k) G ≤ mass (slice n k) (moved n k L R d G) +
      16 * (t : ℝ) * d / Real.sqrt u := by
  have hs (a : ℕ) : moved n k L R a G ⊆ slice n k := fun _ hx => (mem_moved.mp hx).1
  induction d with
  | zero =>
    have heq : moved n k L R 0 G = slice n k ∩ G := by
      ext X
      rw [mem_moved, mem_inter]
      refine and_congr_right fun _ => ⟨?_, fun hx => ⟨X, hx, .start⟩⟩
      rintro ⟨Y, hy, h⟩
      cases h
      exact hy
    simp [heq, inter_eq_right.mpr hg]
  | succ d ih =>
    have h := move_step_mass hk hn ht hu hL hR hl hr (hs d) (hs (d+1)) (by
      intro E he i hi j hj hiE hjE
      obtain ⟨he, Y, hy, h⟩ := mem_moved.mp he
      exact mem_moved.mpr ⟨swap_inside he hjE (hL hi), Y, hy, h.step hi hj hiE hjE⟩)
    rw [Nat.cast_succ, mul_add, add_div, mul_one]
    linarith only [ih, h]

/-- One-sided analogue of the random-chain step in the prefix coupling. -/
theorem move_mass (hk : 2 ≤ k) (hn : 2*k ≤ n) (ht : n ≤ 2*t*k)
    (hu : 0 < u) (hL : L ⊆ range n) (hR : R ⊆ range n) (hl : #L = u) (hr : #R = u)
    (hlt : ∀ i ∈ L, ∀ j ∈ R, i < j) (d : ℕ) (G : Family) (hg : G ⊆ slice n k) :
    ∃ A ⊆ slice n k,
      mass (slice n k) G ≤ mass (slice n k) A + 16 * (t : ℝ) * d / Real.sqrt u ∧
      ∀ X ∈ A, ∃ Y ∈ G, (∀ r, #(Y ∩ range r) ≤ #(X ∩ range r)) ∧
        (∀ r, L ⊆ range r → Disjoint R (range r) → #(X ∩ range r) = #(Y ∩ range r) + d) ∧
        ∀ i ∉ L ∪ R, (i ∈ X ↔ i ∈ Y) := by
  refine ⟨moved n k L R d G, fun _ hx => (mem_moved.mp hx).1,
    moved_mass hk hn ht hu hL hR hl hr d G hg, ?_⟩
  intro X hx
  obtain ⟨_, Y, hy, h⟩ := mem_moved.mp hx
  exact ⟨Y, hy, h.prefix hlt, h.crossing, fun _ hi => h.outside hi⟩

end FixT
