module

public import FixT.ChooseHead

/-! A positive pivot dominated by all head points gives a feasible
restricted table after the head and the pivot have been removed. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {V H U : Edge} {T : Table} {i j s t : ℕ}

def Table.pin (T : Table) (i : ℕ) : Table :=
  ⟨fun A => T.B (insert i A),fun A => T.K (insert i A)⟩

def pinned (V H : Edge) (i : ℕ) := V.erase i \ H

theorem Table.pin_nested (hi : i ∈ V) (hn : Below V T.K T.B) (H : Edge) :
    Below (pinned V H i) (T.pin i).K (T.pin i).B :=
  fun _ ha => hn _ (insert_subset hi (ha.trans ((sdiff_subset ..).trans (erase_subset ..))))

theorem pin_legal (hl : T.Legal V (s+1)) (hH : H ⊆ V) (hh : #H = s)
    (hb : Head V H T.B) (hk : Head V H T.K) (hi : i ∈ V) (hi' : i ∉ H) :
    (T.pin i).Legal (pinned V H i) (s+1) := by
  let D := insert i H
  have hc : #D = s+1 := (card_insert_of_notMem hi').trans (congrArg (·+1) hh)
  let e := (equivFinOfCardEq hc).symm
  have hv : D ⊆ V := insert_subset hi hH
  have he : pinned V H i = V \ D := by ext; simp [pinned,D]; tauto
  rw [he]
  intro A ha hd hA I hI
  let Y := fun l => insert (e l).val (A l)
  have hys (l) : A l ⊆ V := (ha l).trans (sdiff_subset ..)
  have hnm (l) {k} (hk : k ∈ D) : k ∉ A l := fun hm => (mem_sdiff.mp (ha l hm)).2 hk
  have hdis : Pairwise fun l r => Disjoint (Y l) (Y r) := by
    intro l r hne
    have hne' : (e l).val ≠ (e r).val := fun ht => hne (e.injective (Subtype.ext ht))
    apply disjoint_insert_left.mpr
    exact ⟨fun hm => (mem_insert.mp hm).elim hne' (hnm _ (e l).property),
      disjoint_insert_right.mpr ⟨hnm _ (e r).property,hd hne⟩⟩
  have pre (P : Edge → Prop) (hp : Head V H P) (l : Fin (s+1)) (h : P (insert i (A l))) :
      P (Y l) := by
    rcases mem_insert.mp (show (e l).val ∈ insert i H from (e l).property) with h₁|h₁
    · rwa [show Y l = insert i (A l) by unfold Y;rw [h₁]]
    exact hp _ h₁ i hi hi' _ (hys l) (hnm _ (e l).property) (hnm _ (mem_insert_self ..)) h
  have hp := hl Y (fun l => insert_subset (hv (e l).property) (hys l)) hdis
    (fun l => pre _ hb l (hA l)) I (fun l hm => pre _ hk l (hI l hm))
  have hy (l) : #(Y l) = #(A l)+1 := card_insert_of_notMem (hnm _ (e l).property)
  simp_rw [hy] at hp
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hp
  rw [card_sdiff_of_subset hv,hc]
  omega

theorem Table.F_pin (T : Table) (i : ℕ) (ht : 3 ≤ t) (W : Edge) :
    (T.pin i).value t W = bern (p t) W (fun X => T.F t (insert i X)) := by
  have he : (T.pin i).F t = fun X => T.F t (insert i X) := rfl
  rw [← he,(T.pin i).F_mean ht]

theorem gate_pin_value (hd : Disjoint V U) (hi : i ∈ V) (hH : H ⊆ V) (P : Edge → Prop)
    (T : Table) (t : ℕ) :
    ((T.gate V U P).pin i).value t (pinned (V ∪ U) H i) =
      ((T.pin i).gate (pinned V H i) U P).value t (pinned V H i ∪ U) := by
  have hi' := disjoint_left.mp hd hi
  have he : pinned (V ∪ U) H i = pinned V H i ∪ U := by
    ext x
    have hh : x ∈ U → x ∉ H := fun h => disjoint_right.mp (hd.mono_left hH) h
    simp only [pinned,mem_union]
    grind
  have hn : ∀ X ⊆ pinned V H i ∪ U, X ∩ V = X ∩ pinned V H i := by
    intro X hx
    ext x
    have : x ∈ U → x ∉ V := fun h => disjoint_right.mp hd h
    simp only [mem_inter]
    have hh : x ∈ X → x ∈ pinned V H i ∨ x ∈ U := fun h => mem_union.mp (hx h)
    have hh' : x ∈ pinned V H i → x ∈ V := fun h => mem_of_mem_erase (mem_sdiff.mp h).1
    tauto
  rw [he,Table.value,Table.value]
  have hb : prob t (pinned V H i ∪ U) ((T.gate V U P).pin i).B =
      prob t (pinned V H i ∪ U) ((T.pin i).gate (pinned V H i) U P).B :=
    bern_congr fun X hx => by simp only [Table.gate,Table.pin,insert_inter_of_mem hi, hn X hx]
  have hk : prob t (pinned V H i ∪ U) ((T.gate V U P).pin i).K =
      prob t (pinned V H i ∪ U) ((T.pin i).gate (pinned V H i) U P).K :=
    bern_congr fun X hx => by simp only [Table.gate,Table.pin,insert_inter_of_mem hi,
      insert_inter_of_notMem hi', hn X hx]
  rw [hb,hk]

end
end FixT
