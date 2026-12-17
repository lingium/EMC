module

public import FixT.Normalize
public import FixT.Failure

/-! Local certificates for preservation of the partial-partition constraint. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT
noncomputable section
variable {T U : Table} {V A : Edge} {t : ℕ} {P : Edge → Prop}

def bonus (P : Prop) : ℕ := by classical exact if P then 1 else 0


theorem bonus_of {R : Prop} (h : R) : bonus R = 1 := by simp [bonus,h]
theorem bonus_not {R : Prop} (h : ¬R) : bonus R = 0 := by simp [bonus,h]

def Table.cost (T : Table) (X : Edge) := #X + bonus (T.K X)

theorem legal_iff_cost :
    T.Legal V t ↔ ∀ A : Fin t → Edge, (∀ i, A i ⊆ V) →
      Pairwise (fun i j => Disjoint (A i) (A j)) → (∀ i, T.B (A i)) →
      ∑ i, T.cost (A i) ≤ #V := by
  classical
  constructor
  · intro h A ha hd hb
    have hs := h A ha hd hb (univ.filter fun i => T.K (A i)) (fun _ hi => (mem_filter.mp hi).2)
    simpa only [Table.cost,bonus,sum_add_distrib,sum_boole,Nat.cast_id] using hs
  · intro h A ha hd hb I hi
    have he := h A ha hd hb
    simp only [Table.cost,bonus,sum_add_distrib,sum_boole,Nat.cast_id] at he
    exact le_trans (Nat.add_le_add_left (card_le_card
      (show I ⊆ univ.filter (fun i => T.K (A i)) from fun i hi' =>
        mem_filter.mpr ⟨mem_univ _, hi i hi'⟩)) _) he

theorem Table.Legal.refine_rows (h : T.Legal V t)
    (hu : ∀ X ⊆ V, U.B X → ∃ Y ⊆ X, T.B Y ∧ U.cost X ≤ T.cost Y) : U.Legal V t := by
  rw [legal_iff_cost]
  intro A ha hd hb
  choose Y hy hby hc using fun i => hu _ (ha i) (hb i)
  exact (sum_le_sum (fun i _ => hc i)).trans (legal_iff_cost.mp h Y
    (fun i => (hy i).trans (ha i)) (fun i j hij => (hd hij).mono (hy i) (hy j)) hby)

def Table.hull (T : Table) : Table :=
  ⟨fun X => T.B X ∨ ∃ i ∈ X, T.K (X.erase i), T.K⟩

theorem Table.Legal.hull (h : T.Legal V t) (hn : Below V T.K T.B) : T.hull.Legal V t := by
  apply h.refine_rows
  intro X hx hb
  by_cases he : T.B X
  · exact ⟨X,Subset.refl _,he,le_rfl⟩
  obtain ⟨i,hi,hk⟩ := Or.resolve_left hb he
  refine ⟨X.erase i, erase_subset ..,hn _ ((erase_subset ..).trans hx) hk,?_⟩
  change #X + bonus (T.K X) ≤ #(X.erase i) + bonus (T.K (X.erase i))
  rw [bonus_not (mt (hn X hx) he),bonus_of hk,card_erase_add_one hi,add_zero]

theorem Table.hull_extends (hn : Below V T.K T.B) : T.hull.Extends V := by
  intro X hx i _ hk
  by_cases hi : i ∈ X
  · rw [insert_eq_of_mem hi]; exact .inl (hn X hx hk)
  · exact .inr ⟨i,mem_insert_self ..,by rwa [erase_insert hi]⟩

theorem Table.Legal.section_cost {X : Edge} (h : T.Legal V (t+1)) (hx : X ⊆ V)
    (hb : T.B X) (A : Fin t → Edge) (ha : ∀ i, A i ⊆ V \ X)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (hA : ∀ i, T.B (A i)) :
    bonus (T.K X) + ∑ i, T.cost (A i) ≤ #(V \ X) := by
  let C := Fin.cons (α := fun _ => Edge) X A
  have hdis (i) : Disjoint X (A i) := disjoint_right.mpr fun _ hi => (mem_sdiff.mp (ha i hi)).2
  have hc : ∀ i, C i ⊆ V := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact (ha i).trans (sdiff_subset ..)
  have hc' : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact hdis _
    · exact (hdis _).symm
    · exact hd (fun he => hij (congrArg Fin.succ he))
  have hc'' : ∀ i, T.B (C i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hb
    | succ i => exact hA i
  have he := legal_iff_cost.mp h C hc hc' hc''
  rw [Fin.sum_univ_succ] at he
  simp only [C,Fin.cons_zero,Fin.cons_succ] at he
  rw [cost] at he
  rw [card_sdiff_of_subset hx]
  omega

theorem Table.Legal.section_legal {X : Edge} (h : T.Legal V (t+1)) (hx : X ⊆ V)
    (hb : T.B X) : T.Legal (V \ X) t := by
  rw [legal_iff_cost]
  intro A ha hd hA
  exact (Nat.le_add_left ..).trans (h.section_cost hx hb A ha hd hA)

end
end FixT
