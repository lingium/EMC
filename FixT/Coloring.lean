module

public import FixT.Table

/-! Averaging a pointwise constraint over ordered partitions, with empty parts allowed. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT
noncomputable section
variable {V : Edge} {t : ℕ} {i : ℕ} {A : Fin t → Edge}

structure Partition (V : Edge) (A : Fin t → Edge) : Prop where
  sub : ∀ j, A j ⊆ V
  disj : Pairwise fun j l => Disjoint (A j) (A l)
  size : ∑ j, #(A j) = #V

def paint (A : Fin t → Edge) (i : ℕ) (j l : Fin t) :=
  if l = j then insert i (A l) else A l

theorem Partition.paint (h : Partition V A) (hi : i ∉ V) (j : Fin t) :
    Partition (insert i V) (FixT.paint A i j) := by
  have hnot (l) := notMem_mono (h.sub l) hi
  constructor
  · intro l
    unfold FixT.paint
    split
    · exact insert_subset_insert i (h.sub l)
    · exact (h.sub l).trans (subset_insert ..)
  · intro l r hne
    have hd := h.disj hne
    unfold FixT.paint
    split_ifs <;> first | exact hd | exact disjoint_insert_left.mpr ⟨hnot _,hd⟩ |
      exact disjoint_insert_right.mpr ⟨hnot _,hd⟩ | grind
  · have he (l : Fin t) : #(FixT.paint A i j l) = #(A l) + if l = j then 1 else 0 := by
      unfold FixT.paint
      split <;> simp [hnot]
    simp_rw [he]
    rw [sum_add_distrib,h.size,card_insert_of_notMem hi]
    simp

/-- The scalar dual of the uniform one-row marginal. -/
theorem partition_average_rows (ht : 0 < t) (V : Edge) (f : Fin t → Edge → ℝ) (c : ℝ)
    (h : ∀ A : Fin t → Edge, Partition V A → c ≤ ∑ j, f j (A j)) :
    c ≤ ∑ j, bern (p t) V (f j) := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  induction V using Finset.induction_on generalizing f with
  | empty =>
    have hp : Partition ∅ (fun _ : Fin t => ∅) :=
      ⟨fun _ => empty_subset _, fun _ _ _ => by simp, by simp⟩
    simpa [bern,LargeKT.Bridge.weight] using h _ hp
  | @insert i V hi ih =>
    simp_rw [bern_insert hi]
    apply ih (fun j A => (1-p t)*f j A+p t*f j (insert i A))
    intro A ha
    have hh := sum_le_sum (s := univ) (fun j _ => h _ (ha.paint hi j))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at hh
    apply (mul_le_mul_iff_right₀ ht').mp
    refine hh.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => le_of_eq ?_
    have he (l : Fin t) : f j (paint A i l j) =
        f j (A j) + if l = j then f j (insert i (A j)) - f j (A j) else 0 := by
      by_cases he : l = j <;> simp [paint,he,Ne.symm]
    simp_rw [he]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq', ite_eq_left (mem_univ _), p]
    field_simp
    ring

theorem partition_average (ht : 0 < t) (V : Edge) (f : Edge → ℝ) (c : ℝ)
    (h : ∀ A : Fin t → Edge, Partition V A → c ≤ ∑ j, f (A j)) :
    c ≤ (t:ℝ)*bern (p t) V f := by
  simpa using partition_average_rows ht V (fun _ => f) c h

theorem Partition.cons {X : Edge} (hx : X ⊆ V) (h : Partition (V \ X) A) :
    Partition V (Fin.cons (α := fun _ => Edge) X A) := by
  have hd (i) : Disjoint X (A i) := disjoint_right.mpr fun _ hi => (mem_sdiff.mp (h.sub i hi)).2
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact (h.sub i).trans (sdiff_subset ..)
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact hd _
    · exact (hd _).symm
    · exact h.disj (fun he => hij (congrArg Fin.succ he))
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, h.size, card_sdiff_of_subset hx,
      Nat.add_sub_of_le (card_le_card hx)]

theorem Table.Legal.partition {T : Table} (h : T.Legal V t) (ha : Partition V A)
    (j : Fin t) (hj : T.K (A j)) : ∃ l, ¬ T.B (A l) := by
  by_contra! hb
  have hh := h A ha.sub ha.disj hb {j} (by simpa using hj)
  rw [ha.size, card_singleton] at hh
  omega

theorem Table.Legal.failure_conditional {T : Table} {X : Edge} (ht : 0 < t)
    (h : T.Legal V (t+1)) (hx : X ⊆ V) (hb : T.B X) (hk : T.K X) :
    1 ≤ (t:ℝ) * prob t (V \ X) (fun Y => ¬ T.B Y) := by
  apply partition_average ht
  intro A ha
  obtain ⟨j,hj⟩ := h.partition (ha.cons hx) 0 hk
  cases j using Fin.cases with
  | zero => exact (hj hb).elim
  | succ j =>
    have he : ¬T.B (A j) := hj
    exact (flag_of _ he).ge.trans
      (single_le_sum (f := fun i => flag (¬T.B (A i))) (fun _ _ => flag_nonneg _) (mem_univ j))

end
end FixT
