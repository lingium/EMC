module

public import LargeKT.Peel
public import Mathlib.Data.Fintype.Sum

/-! Attaching one distinct outer vertex to each selected root. -/

@[expose] public section

open Finset

namespace LargeKT

variable {F : Family} {W U : Edge} {k n t q s u N : ℕ}

theorem join_matchings (ht : q + s = t)
    (A : Fin q → Edge) (ha : ∀ i, A i ∈ F) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hw : ∀ i, Disjoint (A i) W) (hm : HasMatching (W.powersetCard k ∩ F) s) :
    HasMatching F t := by
  obtain ⟨B, hb, hB⟩ := hm
  have href (i : Fin q) (j : Fin s) : Disjoint (A i) (B j) :=
    (hw i).mono_right (mem_powersetCard.mp (mem_inter.mp (hb j)).1).1
  apply matching_of_rows (ι := Fin q ⊕ Fin s) (by simpa) (Sum.elim A B)
  · rintro (i | j)
    · exact ha i
    · exact (mem_inter.mp (hb j)).2
  · rintro (i | i) (j | j) hij
    · exact hd (fun h => hij (congrArg Sum.inl h))
    · exact href _ _
    · exact (href _ _).symm
    · exact hB (fun h => hij (congrArg Sum.inr h))

theorem anchor_obstruction (hk : 2 ≤ k) (hn : k * t ≤ n) (hN : N = k * t - 1)
    (hf : F ⊆ slice n k) (hs : Shifted F) (hm : Saturated F n k t)
    (hfree : ¬ HasMatching F t) (hu : u + q = N) (ht : q + s = t)
    (hU : U ⊆ range u)
    (A : Fin q → Edge) (ha : ∀ i, A i ∈ (range u).powersetCard (k - 1) ∩ lastLink F N k)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (hr : ∀ i, Disjoint (A i) U) :
    ¬ HasMatching ((insert u U).powersetCard k ∩ F) s := by
  let x := fun i : Fin q => u + 1 + i.val
  have hxi (i : Fin q) : u < x i ∧ x i ≤ N := by unfold x; omega
  have hxi' (i j : Fin q) : x i ∉ A j := by
    have hsub := (mem_powersetCard.mp (mem_inter.mp (ha j)).1).1
    exact fun h => (mem_range.mp (hsub h)).not_ge (hxi i).1.le
  have hinj : Function.Injective x := fun i j he =>
    Fin.ext (Nat.add_left_cancel he)
  intro hmatch
  apply hfree
  refine join_matchings ht (fun i => insert (x i) (A i)) ?_ ?_ ?_ hmatch
  · intro i
    have hx := hxi i
    obtain ⟨has, hac⟩ := mem_powersetCard.mp (mem_inter.mp (ha i)).1
    have hroot := lastLink_fullRoot hf hs hm hfree (A := A i) (hN ▸ (mem_inter.mp (ha i)).2)
    apply hroot _ (subset_insert ..)
    refine mem_slice.mpr ⟨insert_subset (mem_range.mpr (by omega))
      (has.trans (range_mono (by omega))), ?_⟩
    rw [card_insert_of_notMem (hxi' i i), hac]
    omega
  · intro i j hij
    rw [disjoint_insert_left, disjoint_insert_right]
    exact ⟨by simp [hinj.ne hij, hxi'], hxi' j i, hd hij⟩
  · intro i
    have hx := hxi i
    have hxU : x i ∉ U := fun h => (mem_range.mp (hU h)).not_ge hx.1.le
    have hui : u ∉ A i := fun h => Nat.lt_irrefl _
      (mem_range.mp ((mem_powersetCard.mp (mem_inter.mp (ha i)).1).1 h))
    exact disjoint_insert_left.mpr ⟨by simp [hx.1.ne', hxU],
      disjoint_insert_right.mpr ⟨hui, hr i⟩⟩

/-- The failure of dense homogeneous completion on an induced ordered ground set.
The protected vertex u is the last one, and U is the rest of the ground set. -/
structure DenseObstruction where
  k : ℕ
  s : ℕ
  n : ℕ
  u : ℕ
  U : Edge
  F : Family
  top : u < n
  below : U ⊆ range u
  size : #U + 1 = k * s
  uniform : F ⊆ slice n k
  shifted : Shifted F
  free : ¬ HasMatching ((insert u U).powersetCard k ∩ F) s
  link : density U (k - 1) (missingLink (range u) k F u) ≤ 19 / 20

noncomputable def DenseObstruction.innerDefect (b : DenseObstruction) :=
  density b.U b.k (slice b.n b.k \ b.F)

theorem protected_link (hk : k - 1 ≤ u)
    (h : u.choose (k - 1) < 10 * #(lastLink F u k)) :
    density (range u) (k - 1) (missingLink (range u) k F u) < 9 / 10 := by
  let S := slice u (k - 1)
  have hc : #(lastLink F u k) + #(missingLink (range u) k F u) = u.choose (k - 1) := by
    rw [← card_slice]
    exact card_filter_add_card_filter_not (s := S) (fun A => insert u A ∈ F)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hk)
  change mass (slice u (k - 1)) _ < _
  have hsub : missingLink (range u) k F u ⊆ slice u (k - 1) := filter_subset ..
  rw [mass, inter_eq_right.mpr hsub, card_slice, div_lt_iff₀ hp]
  have h' : 10 * #(missingLink (range u) k F u) < 9 * u.choose (k - 1) := by omega
  have h'' : 10 * (#(missingLink (range u) k F u) : ℝ) < 9 * u.choose (k - 1) := by
    exact_mod_cast h'
  linarith

end LargeKT
