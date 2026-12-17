module

public import FixK.Augment
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Repairing a transversal decomposition

Choose a decomposition with as few forbidden rows as possible. If a row is
forbidden, choose an ordered list of k other rows. Cyclically redistribute
their entries and those of the forbidden row, separately in each column.
Every new row receives one fixed entry from the forbidden row. An upper
bound for forbidden tuples through a given entry therefore suffices.
-/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK

namespace Grid

variable {k s : ℕ}

private abbrev Row (k s : ℕ) := Fin (k+1) → Fin s

private def Valid (g : Fin s → Row k s) : Prop :=
  ∀ j, Function.Injective (fun b => g b j)

private abbrev Samples (k : ℕ) (b : Fin s) := Fin k ↪ ↥(univ.erase b)

private def rows {b : Fin s} (d : Samples k b) : Fin (k+1) → Fin s :=
  Fin.cons b (fun i => (d i).val)

private theorem rows_injective {b : Fin s} (d : Samples k b) : Function.Injective (rows d) := by
  rw [rows, Fin.cons_injective_iff]
  refine ⟨?_, fun _ _ h => d.injective (Subtype.ext h)⟩
  rintro ⟨i, hi⟩
  exact (mem_erase.mp (d i).property).1 hi

private theorem select_rows (good : Row k s → Prop) [DecidablePred good] (g : Fin s → Row k s)
    (hg : Valid g) (b : Fin s) (D : ℕ)
    (hdef : ∀ j y, #{x : Row k s | x j = y ∧ ¬ good x} ≤ D)
    (hsize : (k+1)*D < (s-1).descFactorial k) :
    ∃ d : Fin (k+1) → Fin s, Function.Injective d ∧ d 0 = b ∧
      ∀ i, good (fun j => g (d (i-j)) j) := by
  classical
  let turn (i : Fin (k+1)) (d : Samples k b) : Row k s :=
    fun j => g (rows d (i-j)) j
  have hinj (i : Fin (k+1)) : Function.Injective (turn i) := by
    intro d d' h
    apply Function.Embedding.ext
    intro j
    have he := hg (i-j.succ) (congrFun h (i-j.succ))
    change rows d (i-(i-j.succ)) = rows d' (i-(i-j.succ)) at he
    rw [sub_sub_cancel, rows, rows, Fin.cons_succ, Fin.cons_succ] at he
    exact Subtype.ext he
  let fail (i : Fin (k+1)) := univ.filter fun d : Samples k b => ¬good (turn i d)
  have hfail (i : Fin (k+1)) : #(fail i) ≤ D := by
    apply le_trans _ (hdef i (g b i))
    apply card_le_card_of_injOn (turn i) _ (hinj i).injOn
    intro d hd
    exact mem_filter.mpr ⟨mem_univ _, by simp [turn, rows], (mem_filter.mp hd).2⟩
  have hsmall : #(univ.biUnion fail) < #(univ : Finset (Samples k b)) := by
    refine card_biUnion_le.trans_lt ((sum_le_sum fun i _ => hfail i).trans_lt ?_)
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Fintype.card_embedding_eq, Fintype.card_coe, card_erase_of_mem (mem_univ b)] using hsize
  obtain ⟨d, -, hd⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨rows d, rows_injective d, Fin.cons_zero .., ?_⟩
  intro i
  by_contra hi
  exact hd (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)

/-- Replace all selected rows by the cyclic rearrangement. -/
private theorem rearrange (g : Fin s → Row k s) (hg : Valid g)
    (d : Fin (k+1) → Fin s) (hd : Function.Injective d) :
    ∃ f : Fin s → Row k s, Valid f ∧ (∀ i j, f (d i) j = g (d (i-j)) j) ∧
      ∀ a ∉ Set.range d, f a = g a := by
  classical
  let swap (a : Fin s) (j : Fin (k+1)) :=
    if h : a ∈ Set.range d then d (Classical.choose h - j) else a
  have hs (i j : Fin (k+1)) : swap (d i) j = d (i-j) := by
    have hi : d i ∈ Set.range d := ⟨i, rfl⟩
    simp only [swap, dite_eq_left hi, hd (Classical.choose_spec hi)]
  have hinj (j : Fin (k+1)) : Function.Injective (fun a => swap a j) := by
    intro a b he
    change swap a j = swap b j at he
    by_cases ha : a ∈ Set.range d
    · obtain ⟨i, rfl⟩ := ha
      rw [hs] at he
      by_cases hb : b ∈ Set.range d
      · obtain ⟨l, rfl⟩ := hb
        rw [hs] at he
        exact congrArg d (by simpa using congrArg (fun x => x + j) (hd he))
      · rw [show swap b j = b from dite_eq_right hb] at he
        exact (hb ⟨i-j, he⟩).elim
    · rw [show swap a j = a from dite_eq_right ha] at he
      by_cases hb : b ∈ Set.range d
      · obtain ⟨i, rfl⟩ := hb
        rw [hs] at he
        exact (ha ⟨i-j, he.symm⟩).elim
      · rwa [show swap b j = b from dite_eq_right hb] at he
  refine ⟨fun a j => g (swap a j) j, fun j => (hg j).comp (hinj j), ?_, ?_⟩
  · intro i j
    simp only [hs]
  · intro a ha
    simp only [swap, dite_eq_right ha]

/-- A dense relation on `k+1` parts of size `s` contains a transversal matching. -/
theorem transversal_matching (good : (Fin (k+1) → Fin s) → Prop) [DecidablePred good]
    (D : ℕ) (hdef : ∀ j y, #{x : Fin (k+1) → Fin s | x j = y ∧ ¬good x} ≤ D)
    (hsize : (k+1)*D < (s-1).descFactorial k) :
    ∃ f : Fin s → Fin (k+1) → Fin s, (∀ j, Function.Injective (fun i => f i j)) ∧
      ∀ i, good (f i) := by
  classical
  let bad (g : Fin s → Row k s) := univ.filter fun i => ¬good (g i)
  let pool := univ.filter (Valid (k := k) (s := s))
  have hne : pool.Nonempty := ⟨fun i _ => i, mem_filter.mpr ⟨mem_univ _, fun _ => fun _ _ h => h⟩⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_image pool (fun g => #(bad g)) hne
  have hv := (mem_filter.mp hg).2
  refine ⟨g, hv, ?_⟩
  intro b
  by_contra hb
  obtain ⟨d, hd, h0, hgood⟩ := select_rows good g hv b D hdef hsize
  obtain ⟨f, hf, hin, hout⟩ := rearrange g hv d hd
  have hbad : bad f ⊂ bad g := by
    have hpos (i) : good (f (d i)) := (funext (hin i)).symm ▸ hgood i
    constructor
    · intro a ha
      obtain ⟨ha, hna⟩ := mem_filter.mp ha
      have hnot : a ∉ Set.range d := by
        rintro ⟨i, rfl⟩
        exact hna (hpos i)
      rw [hout a hnot] at hna
      exact mem_filter.mpr ⟨ha, hna⟩
    · intro h
      exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ b, hb⟩))).2 (h0 ▸ hpos 0)
  exact (card_lt_card hbad).not_ge (hmin f (mem_filter.mpr ⟨mem_univ _, hf⟩))

end Grid

end FixK
