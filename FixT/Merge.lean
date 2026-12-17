module

public import FixT.Operations
public import FixT.Extension

/-! The diagonal restriction of a standard table can be standardised on
the very same finite ground. No growth in dimension enters the comparison. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {T : Table} {t i j : ℕ} {V : Edge}

theorem diagonal_sub {X : Edge} (hx : X ⊆ V) (i j : ℕ) :
    diagonal i j X ⊆ insert i V := by
  unfold diagonal
  split
  · exact insert_subset_insert i hx
  · exact hx.trans (subset_insert ..)

theorem diagonal_insert {l : ℕ} (hl : l ≠ j) (i : ℕ) (X : Edge) :
    diagonal i j (insert l X) = insert l (diagonal i j X) := by
  simp only [diagonal,mem_insert,hl.symm,false_or]
  split <;> simp [insert_comm]

theorem Standard.merge_extends (h : Standard t (insert i V) T)
    (hu : T.Up (insert i V) i) (hj : j ∈ V) : (T.merge i j).Extends V := by
  intro X hx l hl hk
  change T.K (diagonal i j X) at hk
  change T.B (diagonal i j (insert l X))
  by_cases he : l = j
  · subst l
    by_cases hm : j ∈ X
    · rw [insert_eq_of_mem hm]
      exact h.nested _ (diagonal_sub hx ..) hk
    rw [diagonal,ite_eq_right hm] at hk
    rw [diagonal,ite_eq_left (mem_insert_self ..)]
    have hX := hx.trans (subset_insert i V)
    have hj' : j ∈ insert i V := mem_insert_of_mem hj
    exact (hu _ (insert_subset hj' hX)).1 (h.extend X hX j hj' hk)
  · rw [diagonal_insert he]
    exact h.extend _ (diagonal_sub hx ..) _ (mem_insert_of_mem hl) hk

theorem Standard.merge_normal (h : Standard t (insert i V) T)
    (hi : i ∉ V) (hu : T.Up (insert i V) i) (hj : j ∈ V) :
    Standard t (insert i V) ((T.merge i j).splitAt j i) := by
  let D := T.merge i j
  have hn : Below V D.K D.B := fun X hx => h.nested _ (diagonal_sub hx ..)
  have he := h.merge_extends hu hj
  have hl := h.legal.merge hi hu j
  have hji := ne_of_mem_of_not_mem hj hi
  refine ⟨hl.splitAt hn hj hi, hn.split hj hi, he.split hn hj hi, ?_⟩
  intro l hmem
  by_cases hli : l = i
  · subst l; exact .inr (D.split_down hji _)
  by_cases hlj : l = j
  · subst l; exact .inl (D.split_up hji _)
  rcases h.unate l hmem with h' | h'
  · have hd : D.Up V l := by
      intro A ha
      change (T.B _ → T.B (diagonal i j (insert l A))) ∧ (T.K _ → T.K (diagonal i j (insert l A)))
      rw [diagonal_insert hlj]
      exact h' _ (diagonal_sub ha ..)
    exact .inl (hd.split hj hi hlj hli)
  · have hd : D.Down V l := by
      intro A ha
      change (T.B (diagonal i j (insert l A)) → T.B _) ∧ (T.K (diagonal i j (insert l A)) → T.K _)
      rw [diagonal_insert hlj]
      exact h' _ (diagonal_sub ha ..)
    exact .inr (hd.split hj hi hlj hli)

/-- The objective for the finite-dimensional ratio maximization. -/
def Table.tilt (T : Table) (c : ℝ) (A : Edge) := flag (T.K A) - c * flag (T.zero A)

theorem tilt_mean (T : Table) (t : ℕ) (V : Edge) (c : ℝ) :
    bern (p t) V (T.tilt c) = prob t V T.K - c * (1-prob t V T.B) := by
  unfold Table.tilt
  rw [bern_sub,bern_mul,← Table.zero_mass]
  rfl

theorem tilt_split (hi : i ∈ V) (hj : j ∉ V) (c : ℝ) (T : Table) (t : ℕ) :
    bern (p t) (insert j V) ((T.splitAt i j).tilt c) = bern (p t) V (T.tilt c) := by
  rw [tilt_mean,tilt_mean]
  simp only [Table.splitAt,prob_split hi hj]

theorem merge_nonpos (ht : 3 ≤ t) (h : Standard t V T) {c : ℝ}
    (hmax : ∀ U : Table, Standard t V U →
      bern (p t) V (U.tilt c) ≤ bern (p t) V (T.tilt c))
    (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j) (hu : T.Up V i) :
    Cube.coeff (p t) V (T.tilt c) {i,j} ≤ 0 := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  let W := (V.erase i).erase j
  have hj' := mem_erase.mpr ⟨hne.symm,hj⟩
  have hiW : i ∉ W := notMem_mono (erase_subset ..) (notMem_erase i V)
  have hjW : j ∉ W := notMem_erase j (V.erase i)
  have he : insert j W = V.erase i := insert_erase hj'
  have he' : insert i (insert j W) = V := by rw [he,insert_erase hi]
  have hh : Standard t (insert i (V.erase i)) T := by rwa [insert_erase hi]
  have hu' : T.Up (insert i (V.erase i)) i := by rwa [insert_erase hi]
  have hm := hh.merge_normal (notMem_erase i V) hu' hj'
  rw [insert_erase hi] at hm
  have hgain := merge_gain (z := p t) hiW hjW hne (T.tilt c)
  have hcoeff := pair_coeff hp (by linarith) hiW hjW hne (T.tilt c)
  rw [he',he] at hgain
  rw [he',← hgain] at hcoeff
  have hsplit := tilt_split hj' (notMem_erase i V) c (T.merge i j) t
  rw [insert_erase hi] at hsplit
  rw [hcoeff, sub_nonpos]
  exact hsplit.ge.trans (hmax _ hm)

end
end FixT
