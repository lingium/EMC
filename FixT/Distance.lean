module

public import FixT.Orient

/-! A single-coordinate bound on the movement of each restored upper set. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

def distance (t : ℕ) (V : Edge) (P Q : Edge → Prop) :=
  bern (p t) V (fun X => |flag (P X) - flag (Q X)|)

def Table.dist (T : Table) (t : ℕ) (V : Edge) (U : Table) :=
  distance t V T.B U.B + distance t V T.K U.K

variable {P Q : Edge → Prop} {T U : Table} {V A : Edge} {t i j : ℕ}

theorem distance_nonneg (ht : 3 ≤ t) (V : Edge) (P Q : Edge → Prop) :
    0 ≤ distance t V P Q := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  exact (bern_const ..).ge.trans (bern_le hp.le (by linarith) fun _ _ => abs_nonneg _)

theorem distance_tri (ht : 3 ≤ t) (V : Edge) (P Q R : Edge → Prop) :
    distance t V P R ≤ distance t V P Q + distance t V Q R := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  unfold distance
  rw [← bern_add]
  exact bern_le hp.le (by linarith) fun _ _ => abs_sub_le .. 

theorem restore_eq (hne : i ≠ j) (ha : A ⊆ V) (h : ∀ X ⊆ V, P X → P (insert i X))
    (he : P (A.erase j) ↔ P (insert j (A.erase j))) :
    splitP i j (fun X => P (diagonal j i X)) A ↔ P A := by
  rw [splitP_eq hne]
  have hi := notMem_erase i (A.erase j)
  have hh := h _ (((erase_subset i _).trans (erase_subset j A)).trans ha)
  simp only [diagonal,hi,ite_false,mem_insert_self,ite_true]
  by_cases hi' : i ∈ A
  · have hm := mem_erase.mpr ⟨hne,hi'⟩
    rw [insert_erase hm] at hh ⊢
    by_cases hj : j ∈ A
    · rw [insert_erase hj]
      simp [sortBits,hi',hj]
    rw [erase_eq_of_notMem hj] at he hh ⊢
    simp only [sortBits,hi',hj]; tauto
  have hi'' := notMem_mono (erase_subset j A) hi'
  rw [erase_eq_of_notMem hi''] at hh ⊢
  by_cases hj : j ∈ A
  · have hh' := h A ha
    rw [insert_comm j i,insert_erase hj]
    rw [insert_erase hj] at he
    simp only [sortBits,hi',hj]; tauto
  rw [erase_eq_of_notMem hj]
  simp only [sortBits,hi',hj]; tauto

theorem restore_dist (ht : 3 ≤ t) (_hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j)
    (hu : ∀ X ⊆ V, P X → P (insert i X)) (hd : ∀ X ⊆ V, P (insert j X) → P X) :
    distance t V P (splitP i j (fun X => P (diagonal j i X))) ≤
      prob t (V.erase j) (fun A => P A ∧ ¬ P (insert j A)) := by
  let f (A : Edge) := flag (P A ∧ ¬P (insert j A))
  have heq : prob t (V.erase j) (fun A => P A ∧ ¬ P (insert j A)) =
      bern (p t) V (fun A => f (A.erase j)) := by
    conv_rhs => arg 2; rw [← insert_erase hj]
    rw [bern_insert (notMem_erase j V)]
    exact bern_congr fun A ha => by
      have hn := notMem_mono ha (notMem_erase j V)
      rw [erase_insert hn,erase_eq_of_notMem hn]; unfold f; ring
  obtain ⟨hp,hq,hpq⟩ := probs ht
  rw [heq]
  apply bern_le hp.le (by linarith)
  intro A ha
  have hh := hd _ ((erase_subset j _).trans ha)
  by_cases h : P (A.erase j) ∧ ¬ P (insert j (A.erase j))
  · rw [show f _ = 1 from flag_of _ h,abs_le]
    exact ⟨by linarith only [flag_nonneg (P A),flag_le_one (splitP i j (fun X => P (diagonal j i X)) A)],
      by linarith only [flag_le_one (P A),flag_nonneg (splitP i j (fun X => P (diagonal j i X)) A)]⟩
  have hc : P (A.erase j) ↔ P (insert j (A.erase j)) := by tauto
  rw [propext (restore_eq hne ha hu hc),sub_self,abs_zero]
  exact flag_nonneg _

theorem restore_dist_bound (ht : 3 ≤ t) (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j)
    (hu : T.Up V i) (hd : T.Down V j) :
    T.dist t V (restore T i j) ≤ prob t (V.erase j) (T.dropHigh j) +
      prob t (V.erase j) (T.dropLow j) := by
  rw [Table.dist,add_comm]
  exact add_le_add (restore_dist ht hi hj hne (fun X hx => (hu X hx).2) (fun X hx => (hd X hx).2))
    (restore_dist ht hi hj hne (fun X hx => (hu X hx).1) (fun X hx => (hd X hx).1))

end
end FixT
