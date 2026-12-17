module

public import FixT.Table
public import Common.Swap

/-! Compression on a pair, including an extra coordinate with no initial influence. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {P Q : Edge → Prop} {i j t : ℕ} {V A : Edge} {T : Table}

def Table.Up (T : Table) (V : Edge) (i : ℕ) :=
  ∀ A ⊆ V, (T.B A → T.B (insert i A)) ∧ (T.K A → T.K (insert i A))

def Table.Down (T : Table) (V : Edge) (i : ℕ) :=
  ∀ A ⊆ V, (T.B (insert i A) → T.B A) ∧ (T.K (insert i A) → T.K A)

def Table.Unate (T : Table) (V : Edge) : Prop :=
  ∀ i ∈ V, T.Up V i ∨ T.Down V i

def exchange (i j : ℕ) (A : Edge) := A.map (Equiv.swap i j).toEmbedding

theorem exchange_fixes (h : i ∈ A ↔ j ∈ A) : exchange i j A = A := by
  ext x
  simp only [exchange,mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_def]
  split_ifs <;> grind

theorem exchange_side (h : i ∈ A) (h' : j ∉ A) :
    exchange i j A = insert j (A.erase i) := by
  have hij := ne_of_mem_of_not_mem h h'
  ext x
  simp only [exchange,mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_def,mem_insert,mem_erase]
  split_ifs <;> grind

def prefer (i j : ℕ) (P : Edge → Prop) (A : Edge) : Prop :=
  if i ∈ A then P A ∨ P (exchange i j A) else P A ∧ P (exchange i j A)

def Table.prefer (T : Table) (i j : ℕ) : Table :=
  ⟨FixT.prefer i j T.B, FixT.prefer i j T.K⟩

theorem Table.Legal.prefer (h : T.Legal V t) (hn : ∀ A ⊆ V, T.K A → T.B A) (hi : i ∈ V) (hj : j ∈ V) :
    (T.prefer i j).Legal V t := by
  classical
  intro A ha hd hb I hk
  by_cases h0 : ∀ l, T.B (A l) ∧ (l ∈ I → T.K (A l))
  · exact h A ha hd (fun l => (h0 l).1) I (fun l => (h0 l).2)
  have hm : ∃ l, ¬(T.B (A l) ∧ (l ∈ I → T.K (A l))) := not_forall.mp h0
  obtain ⟨l,hl⟩ := hm
  have hgl : i ∈ A l := by
    by_contra hni
    apply hl
    constructor
    · exact (show T.B (A l) ∧ _ by simpa only [Table.prefer,FixT.prefer,ite_eq_right hni] using hb l).1
    · intro hli
      have hh : FixT.prefer i j T.K (A l) := hk l hli
      rw [FixT.prefer,ite_eq_right hni] at hh
      exact hh.1
  have he (r) : T.B (exchange i j (A r)) ∧ (r ∈ I → T.K (exchange i j (A r))) := by
    have h1 : FixT.prefer i j T.B (A r) := hb r
    have h2 : r ∈ I → FixT.prefer i j T.K (A r) := hk r
    by_cases hr : i ∈ A r
    · have her : r = l := by
        by_contra hne
        exact disjoint_left.mp (hd hne) hr hgl
      subst r
      simp only [FixT.prefer,ite_eq_left hr] at h1 h2
      have h3 := hn (A l) (ha l)
      have h4 := hn (exchange i j (A l)) ((map_subset_map.mpr (ha l)).trans_eq (ground_swap hi hj))
      grind
    · simp only [FixT.prefer,ite_eq_right hr] at h1 h2
      exact ⟨h1.2,fun hr' => (h2 hr').2⟩
  have hh := h (fun r => exchange i j (A r))
    (fun r => (map_subset_map.mpr (ha r)).trans_eq (ground_swap hi hj))
    (fun _ _ hne => (disjoint_map _).mpr (hd hne))
    (fun r => (he r).1) I (fun r => (he r).2)
  simpa only [exchange,card_map] using hh

def Table.dummy (T : Table) (j : ℕ) : Table :=
  ⟨fun A => T.B (A.erase j), fun A => T.K (A.erase j)⟩

theorem sum_erase_bound (j : ℕ) {A : Fin t → Edge}
    (hd : Pairwise fun l r => Disjoint (A l) (A r)) :
    ∑ l, #(A l) ≤ (∑ l, #((A l).erase j)) + 1 := by
  let I := univ.filter (fun l => j ∈ A l)
  have hh : #I ≤ 1 := card_le_one.mpr fun l hl r hr => by
    by_contra hne
    exact disjoint_left.mp (hd hne) (mem_filter.mp hl).2 (mem_filter.mp hr).2
  have he (l : Fin t) : #(A l) = #((A l).erase j) + if j ∈ A l then 1 else 0 := by
    by_cases h : j ∈ A l
    · rw [ite_eq_left h,card_erase_add_one h]
    · rw [ite_eq_right h,erase_eq_of_notMem h,add_zero]
  conv_lhs => arg 2; ext l; rw [he]
  rw [sum_add_distrib,sum_boole]
  exact Nat.add_le_add_left hh _

theorem Table.Legal.dummy (h : T.Legal V t) (hj : j ∉ V) :
    (T.dummy j).Legal (insert j V) t := by
  intro A ha hd hb I hi
  have he (l) : (A l).erase j ⊆ V := fun _ hm =>
    (mem_insert.mp (ha l (mem_of_mem_erase hm))).resolve_left (mem_erase.mp hm).1
  have hs := h (fun l => (A l).erase j) he (fun _ _ hne =>
    (hd hne).mono (erase_subset ..) (erase_subset ..)) hb I hi
  rw [card_insert_of_notMem hj]
  have := sum_erase_bound j hd
  omega

def splitP (i j : ℕ) (P : Edge → Prop) (A : Edge) : Prop :=
  prefer i j (fun X => P (X.erase j)) A

def Table.splitAt (T : Table) (i j : ℕ) : Table := ⟨splitP i j T.B,splitP i j T.K⟩

theorem erase_sub (ha : A ⊆ insert j V) : A.erase j ⊆ V := fun _ hm =>
  (mem_insert.mp (ha (mem_of_mem_erase hm))).resolve_left (mem_erase.mp hm).1

theorem Table.Legal.splitAt (h : T.Legal V t) (hn : ∀ A ⊆ V, T.K A → T.B A)
    (hi : i ∈ V) (hj : j ∉ V) : (T.splitAt i j).Legal (insert j V) t :=
  (h.dummy hj).prefer (fun _ ha => hn _ (erase_sub ha)) (mem_insert_of_mem hi) (mem_insert_self ..)

def sortBits (x y : Prop) (a b : Prop) :=
  (a ∧ b) ∨ (x ∧ ¬y ∧ (a ∨ b)) ∨ (¬x ∧ ¬y ∧ a) ∨ (x ∧ y ∧ b)

theorem splitP_eq (hij : i ≠ j) (P : Edge → Prop) (A : Edge) :
    splitP i j P A ↔ sortBits (i ∈ A) (j ∈ A) (P ((A.erase j).erase i))
      (P (insert i ((A.erase j).erase i))) := by
  unfold splitP prefer sortBits
  dsimp only
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · have h := mem_erase.mpr ⟨hij,hi⟩
    rw [exchange_fixes (iff_of_true hi hj),insert_erase (s := A.erase j) h]
    simp [hi,hj]
  · rw [exchange_side hi hj,erase_eq_of_notMem hj,
      erase_insert (notMem_mono (erase_subset ..) hj),insert_erase hi]
    simp [hi,hj]; tauto
  · have he : exchange i j A = insert i (A.erase j) := by
      rw [exchange,Equiv.swap_comm]
      exact exchange_side hj hi
    rw [he,erase_insert_of_ne hij,erase_idem,erase_eq_of_notMem (notMem_mono (erase_subset ..) hi)]
    simp [hi,hj]
  · rw [exchange_fixes (iff_of_false hi hj),erase_eq_of_notMem hj,erase_eq_of_notMem hi]
    simp [hi,hj]; tauto

end
end FixT
