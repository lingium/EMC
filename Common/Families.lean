module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic.Linarith

/-! Finite families for the existence theorem. Vertices are numbered from zero. -/

@[expose] public section

open Finset

namespace LargeKT

abbrev Edge := Finset ℕ
abbrev Family := Finset Edge

def slice (n k : ℕ) : Family := (range n).powersetCard k

def clique (k t : ℕ) := (k * t - 1).choose k

def star (n k t : ℕ) := n.choose k - (n - (t - 1)).choose k

def bound (n k t : ℕ) := max (clique k t) (star n k t)

/-- A labelled matching. For positive rank the disjoint rows are automatically distinct. -/
def HasMatching (F : Family) (t : ℕ) : Prop :=
  ∃ E : Fin t → Edge, (∀ i, E i ∈ F) ∧ Pairwise (fun i j => Disjoint (E i) (E j))

def EMC (n k t : ℕ) : Prop :=
  ∀ F : Family, F ⊆ slice n k → ¬ HasMatching F t → #F ≤ bound n k t

/-- The existence claim of the main text, with no specified numeric threshold. -/
def LargeParameterEMC : Prop :=
  ∃ K : ℕ, 2 ≤ K ∧ ∀ k t n : ℕ, K ≤ k → K ≤ t → k * t ≤ n → EMC n k t

def Shifted (F : Family) : Prop :=
  ∀ ⦃E⦄, E ∈ F → ∀ ⦃i j : ℕ⦄, i < j → i ∉ E → j ∈ E → insert i (E.erase j) ∈ F

def Saturated (F : Family) (n k t : ℕ) : Prop :=
  ∀ ⦃E⦄, E ∈ slice n k → E ∉ F → HasMatching (insert E F) t

def FullRoot (F : Family) (n k : ℕ) (R : Edge) : Prop :=
  ∀ ⦃E⦄, E ∈ slice n k → R ⊆ E → E ∈ F

variable {n m k t : ℕ} {E : Edge} {F G : Family}

@[simp] theorem mem_slice : E ∈ slice n k ↔ E ⊆ range n ∧ #E = k := mem_powersetCard

@[simp] theorem card_slice (n k : ℕ) : #(slice n k) = n.choose k := by
  simp [slice]

theorem slice_mono (h : m ≤ n) : slice m k ⊆ slice n k :=
  powersetCard_mono (range_mono h)

theorem HasMatching.mono (h : HasMatching F t) (hFG : F ⊆ G) : HasMatching G t := by
  obtain ⟨E, hE, hd⟩ := h
  exact ⟨E, fun i => hFG (hE i), hd⟩

theorem disjoint_total {ι : Type*} [Fintype ι] {f : ι → Edge}
    (h : Pairwise (fun i j => Disjoint (f i) (f j))) (hs : ∀ i, f i ⊆ E) :
    ∑ i, #(f i) ≤ #E := by
  rw [← card_biUnion (s := univ) (t := f) (fun i _ j _ hne => h hne)]
  exact card_le_card (biUnion_subset.mpr fun i _ => hs i)

/-- Counts in a prefix are additive on any matching. -/
theorem matching_capacity {f : Fin t → Edge}
    (h : Pairwise (fun i j => Disjoint (f i) (f j))) (x : ℕ) :
    ∑ i, #(f i ∩ range x) ≤ x := by
  calc
    _ ≤ #(range x) := disjoint_total
      (fun _ _ hij => (h hij).mono (inter_subset_left ..) (inter_subset_left ..))
      (fun _ => inter_subset_right ..)
    _ = x := card_range x

theorem rank_bounds (hk : 2 ≤ k) (ht : 2 ≤ t) :
    k + (t - 1) ≤ k * t - 1 := by
  have h := Nat.mul_le_mul (show 1 ≤ k - 1 by omega) (show 1 ≤ t - 1 by omega)
  have h' : (k - 1) * (t - 1) = k * t - k - (t - 1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul]
  omega

theorem emc_small (h : n ≤ k * t - 1) : EMC n k t := by
  intro F hs _
  apply (card_le_card hs).trans
  rw [card_slice]
  exact (Nat.choose_le_choose k h).trans (le_max_left ..)

end LargeKT
