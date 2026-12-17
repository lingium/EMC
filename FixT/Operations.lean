module

public import FixT.Legal

/-! Two maps on the feasible set that remove one coordinate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {i j t : ℕ} {T : Table} {V : Edge}

/-- A row receiving the removed point can depend on the partition. -/
theorem legal_of_paint (hi : i ∉ V) (h : T.Legal (insert i V) t) {U : Table}
    (lift : ∀ A : Fin t → Edge, (∀ r, A r ⊆ V) →
      Pairwise (fun l r => Disjoint (A l) (A r)) → (∀ r, U.B (A r)) →
      ∀ I : Finset (Fin t), (∀ r ∈ I, U.K (A r)) → I.Nonempty →
        ∃ l, (∀ r, T.B (paint A i l r)) ∧ (∀ r ∈ I, T.K (paint A i l r))) :
    U.Legal V t := by
  intro A ha hd hb I hk
  by_cases hI : I.Nonempty
  · obtain ⟨l,hb',hk'⟩ := lift A ha hd hb I hk hI
    have hi' (r) := notMem_mono (ha r) hi
    have hp (r) : paint A i l r ⊆ insert i V := by
      unfold paint
      split
      · exact insert_subset_insert i (ha r)
      · exact (ha r).trans (subset_insert ..)
    have hd' : Pairwise fun r s => Disjoint (paint A i l r) (paint A i l s) := by
      intro r s hrs
      have hh := hd hrs
      unfold paint
      split_ifs <;> first | exact hh | exact disjoint_insert_left.mpr ⟨hi' _,hh⟩ |
        exact disjoint_insert_right.mpr ⟨hi' _,hh⟩ | grind
    have hs := h _ hp hd' hb' I hk'
    have he (r) : #(paint A i l r) = #(A r) + if r = l then 1 else 0 := by
      unfold paint
      split <;> simp [hi']
    simp_rw [he] at hs
    rw [sum_add_distrib,card_insert_of_notMem hi,sum_ite_eq',ite_eq_left (mem_univ _)] at hs
    omega
  · rw [not_nonempty_iff_eq_empty.mp hI,card_empty,add_zero]
    exact disjoint_total hd ha

def Table.delete (T : Table) (i : ℕ) : Table := ⟨T.B,fun X => T.K (insert i X)⟩

theorem Table.Legal.delete (hi : i ∉ V) (h : T.Legal (insert i V) t)
    (hn : Below (insert i V) T.K T.B) (hd : T.Down (insert i V) i) : (T.delete i).Legal V t := by
  apply legal_of_paint hi h
  intro A ha _ hb I hk hI
  obtain ⟨l,hl⟩ := hI
  have hm : T.K (insert i (A l)) := hk l hl
  -- Only one of the high rows needs to use the removed point when
  -- the coordinate is decreasing.
  refine ⟨l,?_,?_⟩
  · intro r
    by_cases hr : r = l
    · subst r
      simpa [paint] using hn _ (insert_subset_insert i (ha l)) hm
    · simpa only [paint,ite_eq_right hr] using (show T.B (A r) from hb r)
  · intro r hr
    have hh : T.K (insert i (A r)) := hk r hr
    unfold paint
    split
    · exact hh
    · exact (hd _ ((ha r).trans (subset_insert ..))).2 hh

def diagonal (i j : ℕ) (X : Edge) := if j ∈ X then insert i X else X

def Table.merge (T : Table) (i j : ℕ) : Table :=
  ⟨fun X => T.B (diagonal i j X),fun X => T.K (diagonal i j X)⟩

theorem Table.Legal.merge (hi : i ∉ V) (h : T.Legal (insert i V) t)
    (hu : T.Up (insert i V) i) (j : ℕ) : (T.merge i j).Legal V t := by
  apply legal_of_paint hi h
  intro A ha hd hb I hk hI
  obtain ⟨l,hl⟩ : ∃ l, ∀ r, j ∈ A r → r = l := by
    by_cases he : ∃ r, j ∈ A r
    · obtain ⟨l,hl⟩ := he
      refine ⟨l, fun r hr => ?_⟩
      by_contra hne
      exact disjoint_left.mp (hd hne) hr hl
    · exact ⟨hI.choose,fun r hr => (he ⟨r,hr⟩).elim⟩
  have hpoint (r : Fin t) :
      (T.B (diagonal i j (A r)) → T.B (paint A i l r)) ∧
      (T.K (diagonal i j (A r)) → T.K (paint A i l r)) := by
    unfold diagonal paint
    by_cases hr : r = l
    · rw [ite_eq_left hr]
      split
      · exact ⟨id,id⟩
      · exact hu _ ((ha r).trans (subset_insert ..))
    · rw [ite_eq_right hr,ite_eq_right (mt (hl r) hr)]
      exact ⟨id,id⟩
  exact ⟨l,fun r => (hpoint r).1 (hb r),fun r hr => (hpoint r).2 (hk r hr)⟩

theorem merge_gain {z : ℝ} (hi : i ∉ V) (hj : j ∉ V) (hne : i ≠ j) (f : Edge → ℝ) :
    bern z (insert j V) (fun X => f (diagonal i j X)) -
      bern z (insert i (insert j V)) f =
    z*(1-z) * bern z V (Cube.diff j (Cube.diff i f)) := by
  have hi' : i ∉ insert j V := by simp [hne,hi]
  rw [bern_insert hi',bern_insert hj,bern_insert hj, ← bern_sub, ← bern_mul]
  apply bern_congr
  intro A ha
  simp only [diagonal,notMem_mono ha hj,ite_false,mem_insert_self,ite_true,Cube.diff]
  ring

theorem pair_coeff {z : ℝ} (hz : 0 < z) (hz' : z < 1) (hi : i ∉ V)
    (hj : j ∉ V) (hne : i ≠ j) (f : Edge → ℝ) :
    Cube.coeff z (insert i (insert j V)) f {i,j} =
      z*(1-z) * bern z V (Cube.diff j (Cube.diff i f)) := by
  have hi' : i ∉ insert j V := by simp [hne,hi]
  rw [Cube.coeff_insert hz hz' hi' (singleton_subset_iff.mpr (mem_insert_self ..)),
    Cube.singleton hz hz' (mem_insert_self j V), erase_insert hj,
    ← mul_assoc, ← sq,Cube.sd_sq hz hz']

end
end FixT
