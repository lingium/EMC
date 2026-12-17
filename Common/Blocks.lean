module

public import Common.Families
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm

/-! Counting disjoint blocks by averaging over a finite permutation group.
All the inequalities in this module are over ℕ. -/

@[expose] public section

open Finset

namespace LargeKT

variable {α ι : Type} [Fintype α] [Fintype ι] {Q : Edge} {k t n : ℕ}

/-- The average of a statistic on a permuted fixed set equals its uniform slice average. -/
theorem uniform_block [DecidableEq α] (A : Finset α) (hk : #A = k) (f : Finset α → ℕ) :
    (Fintype.card α).choose k * ∑ σ : Equiv.Perm α, f (A.map σ.toEmbedding) =
      Fintype.card (Equiv.Perm α) * ∑ B ∈ univ.powersetCard k, f B := by
  classical
  let S : Finset (Finset α) := univ.powersetCard k
  have hrow (B : Finset α) (hb : B ∈ S) :
      ∑ σ : Equiv.Perm α, f (A.map σ.toEmbedding) =
        ∑ σ : Equiv.Perm α, f (B.map σ.toEmbedding) := by
    obtain ⟨τ, rfl⟩ := Equiv.Perm.exists_map_finset_eq A B
      (hk.trans (mem_powersetCard.mp hb).2.symm)
    symm
    simp_rw [map_map]
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f (A.map σ.toEmbedding))
  have hcol (σ : Equiv.Perm α) : ∑ B ∈ S, f (B.map σ.toEmbedding) = ∑ B ∈ S, f B := by
    refine sum_bij' (fun B _ => B.map σ.toEmbedding) (fun B _ => B.map σ.symm.toEmbedding)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · simp [S]
    · simp [S]
    · intro B _
      ext
      simp [mem_map_equiv]
    · intro B _
      ext
      simp [mem_map_equiv]
  calc
    _ = ∑ _B ∈ S, ∑ σ : Equiv.Perm α, f (A.map σ.toEmbedding) := by simp [S]
    _ = ∑ B ∈ S, ∑ σ : Equiv.Perm α, f (B.map σ.toEmbedding) := sum_congr rfl hrow
    _ = _ := by rw [sum_comm]; simp_rw [hcol]; simp [S]

private def label (Q : Edge) : Q ↪ ℕ := Function.Embedding.subtype (· ∈ Q)

private theorem sum_on_ground (Q : Edge) (k : ℕ) (f : Edge → ℕ) :
    ∑ B ∈ (univ : Finset Q).powersetCard k, f (B.map (label Q)) =
      ∑ B ∈ Q.powersetCard k, f B := by
  have h : (univ : Finset Q).map (label Q) = Q := by
    rw [univ_eq_attach]
    exact attach_map_val
  have hs := powersetCard_map (label Q) k univ
  rw [h] at hs
  rw [hs, sum_map]
  rfl

theorem disjoint_blocks (h : k * Fintype.card ι ≤ Fintype.card α) :
    ∃ A : ι → Finset α, (∀ i, #(A i) = k) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) := by
  have hle : Fintype.card (Fin k × ι) ≤ Fintype.card α := by simpa
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let g : ι → Fin k ↪ α := fun i => ⟨fun x => e (x, i),
    fun _ _ he => congrArg Prod.fst (e.injective he)⟩
  refine ⟨fun i => univ.map (g i), fun i => by simp, ?_⟩
  intro i j hij
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨x, _, rfl⟩ := mem_map.mp hv
  obtain ⟨y, _, hxy⟩ := mem_map.mp hv'
  exact hij (congrArg Prod.snd (e.injective hxy.symm))

/-- If every choice of disjoint blocks incurs a cost of at least d, the same
lower bound holds on the sum of the uniform expectations of the individual costs. -/
theorem block_cost (hQ : k * Fintype.card ι ≤ #Q) (cost : ι → Edge → ℕ) (d : ℕ)
    (h : ∀ A : ι → Edge, (∀ i, A i ∈ Q.powersetCard k) →
      Pairwise (fun i j => Disjoint (A i) (A j)) → d ≤ ∑ i, cost i (A i)) :
    (#Q).choose k * d ≤ ∑ i, ∑ B ∈ Q.powersetCard k, cost i B := by
  classical
  obtain ⟨A, ha, hd⟩ := disjoint_blocks (α := Q) (ι := ι) (k := k) (by simpa)
  let block (σ : Equiv.Perm Q) (i : ι) := ((A i).map σ.toEmbedding).map (label Q)
  have hσ (σ : Equiv.Perm Q) : d ≤ ∑ i, cost i (block σ i) := by
    apply h
    · intro i
      refine mem_powersetCard.mpr ⟨?_, by simp [block, ha]⟩
      intro v hv
      obtain ⟨x, _, rfl⟩ := mem_map.mp hv
      exact x.property
    · exact fun _ _ hij => (disjoint_map _).mpr ((disjoint_map _).mpr (hd hij))
  have hi (i : ι) : (#Q).choose k * ∑ σ : Equiv.Perm Q, cost i (block σ i) =
      Fintype.card (Equiv.Perm Q) * ∑ B ∈ Q.powersetCard k, cost i B := by
    have he := uniform_block (A i) (ha i) (fun B => cost i (B.map (label Q)))
    rw [Fintype.card_coe] at he
    rw [← sum_on_ground]
    exact he
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Equiv.Perm Q))
  calc
    _ = (#Q).choose k * ∑ _ : Equiv.Perm Q, d := by simp [mul_left_comm]
    _ ≤ (#Q).choose k * ∑ σ : Equiv.Perm Q, ∑ i, cost i (block σ i) :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun σ _ => hσ σ))
    _ = _ := by rw [sum_comm, mul_sum, mul_sum]; exact sum_congr rfl (fun i _ => hi i)

/-- Union bound for bad blocks, without any independence assumption. -/
theorem blocking_families (hQ : k * Fintype.card ι ≤ #Q) (D : ι → Family)
    (h : ∀ A : ι → Edge, (∀ i, A i ∈ Q.powersetCard k) →
      Pairwise (fun i j => Disjoint (A i) (A j)) → ∃ i, A i ∈ D i) :
    (#Q).choose k ≤ ∑ i, #(D i) := by
  let cost := fun i B => if B ∈ D i then 1 else 0
  have hcost : ∀ A : ι → Edge, (∀ i, A i ∈ Q.powersetCard k) →
      Pairwise (fun i j => Disjoint (A i) (A j)) → 1 ≤ ∑ i, cost i (A i) := by
    intro A ha hd
    obtain ⟨i, hi⟩ := h A ha hd
    have he := single_le_sum (f := fun j => cost j (A j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
    simpa [cost, hi] using he
  have hb := block_cost hQ cost 1 hcost
  rw [mul_one] at hb
  apply hb.trans
  refine sum_le_sum fun i _ => ?_
  dsimp only [cost]
  rw [sum_boole, Nat.cast_id]
  exact card_le_card (fun _ he => (mem_filter.mp he).2)

/-- An arbitrary family with no t-matching must miss at least a 1/t fraction
of the k-sets in every induced ground set of size at least kt. -/
theorem missing_density {F : Family} (hQ : k * t ≤ #Q) (hf : ¬ HasMatching F t) :
    (#Q).choose k ≤ t * #(Q.powersetCard k \ F) := by
  have hb := blocking_families (ι := Fin t) (Q := Q) (k := k) (by simpa)
    (fun _ => Q.powersetCard k \ F) (by
      intro A ha hd
      by_contra! h
      exact hf ⟨A, fun i => by
        by_contra he
        exact h i (mem_sdiff.mpr ⟨ha i, he⟩), hd⟩)
  simpa using hb

theorem perfect_ground_clique_bound (hk : 0 < k) (ht : 0 < t)
    {F : Family} (hs : F ⊆ slice (k * t) k) (hf : ¬ HasMatching F t) :
    #F ≤ clique k t := by
  have hb : (k * t).choose k ≤ t * #(slice (k * t) k \ F) := by
    simpa only [card_range, slice] using
      (missing_density (Q := range (k * t)) (k := k) (by simp) hf)
  have he : (k * t).choose k = t * (k * t - 1).choose (k - 1) := by
    cases t with
    | zero => omega
    | succ t =>
      rw [Nat.mul_comm k, Nat.succ_mul]
      exact Nat.choose_mul_add hk.ne'
  rw [he] at hb
  have hlow := Nat.le_of_mul_le_mul_left hb ht
  have htot := card_sdiff_add_card_inter (slice (k * t) k) F
  rw [card_slice, inter_eq_right.mpr hs] at htot
  have hpas := Nat.choose_succ_succ (k * t - 1) (k - 1)
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.mul_pos hk ht),
    Nat.succ_eq_add_one, Nat.sub_add_cancel hk] at hpas
  unfold clique
  omega

theorem emc_perfect_ground (hk : 0 < k) (ht : 0 < t) : EMC (k * t) k t := by
  intro F hs hf
  exact (perfect_ground_clique_bound hk ht hs hf).trans (le_max_left ..)

end LargeKT
