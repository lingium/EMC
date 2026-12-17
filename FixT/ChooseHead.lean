module

public import FixT.SortHead

/-! Choose the head of an extremal table, using only its original coordinates.
When the number of increasing points is small the auxiliary block fills the head. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {s t : ℕ} {T U : Table} {V H : Edge}

theorem potential_bound (V H : Edge) (T : Table) :
    potential V H T ≤ #H*(#V.powerset+#V.powerset) := by
  have hh (i : ℕ) (P : Edge → Prop) : totalHit V i P ≤ #V.powerset := by
    have h : ∀ A, hit i P A ≤ 1 := by intro A; unfold hit bonus; split_ifs <;> omega
    simpa [totalHit] using sum_le_sum (s := V.powerset) (fun A _ => h A)
  simpa [potential] using sum_le_sum (s := H) (fun i _ => add_le_add (hh i T.B) (hh i T.K))

theorem sorted_optimum (h : Optimum t V T) (hv : H ⊆ V) (hu : ∀ i ∈ H, T.Up V i) :
    ∃ U, Optimum t V U ∧ ratio t V U = ratio t V T ∧ (∀ i ∈ H, U.Up V i) ∧
      Head V H U.B ∧ Head V H U.K := by
  classical
  let P (U : Table) := Optimum t V U ∧ ratio t V U = ratio t V T ∧ ∀ i ∈ H, U.Up V i
  let I := (range (#H*(#V.powerset+#V.powerset)+1)).filter fun k => ∃ U, P U ∧ potential V H U = k
  have hI (U) (hh : P U) : potential V H U ∈ I :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (potential_bound ..)),U,hh,rfl⟩
  have he : I.Nonempty := ⟨_,hI T ⟨h,rfl,hu⟩⟩
  obtain ⟨U,⟨ho,hr,hup⟩,hmax⟩ := (mem_filter.mp (I.max'_mem he)).2
  have hh (i) (hi : i ∈ H) (j) (hj : j ∈ V) (hn : j ∉ H) :
      Priority V U.B i j ∧ Priority V U.K i j := by
    by_cases huj : U.Up V j
    · obtain ⟨hs,hdir⟩ := ho.toStandard.prefer (hv hi) hj (hup i hi) huj
      have hb : prob t V (U.prefer i j).B = prob t V U.B := prob_prefer (hv hi) hj ..
      have hk : prob t V (U.prefer i j).K = prob t V U.K := prob_prefer (hv hi) hj ..
      have hz : prob t V (U.prefer i j).zero = prob t V U.zero := by
        rw [Table.zero_mass,Table.zero_mass,hb]
      have hr' : ratio t V (U.prefer i j) = ratio t V U := by rw [ratio,ratio,hz,hk]
      have hp : P (U.prefer i j) := by
        refine ⟨⟨hs,by rw [hz]; exact ho.positive,?_⟩,hr'.trans hr,
          fun k h => hdir.inc _ (hv h) (hup k h)⟩
        rw [hr']; exact ho.maximal
      have hs' := I.le_max' _ (hI _ hp)
      by_contra hf
      exact (potential_gain hv hi hj hn (not_and_or.mp hf)).not_ge (hs'.trans_eq hmax.symm)
    have hd := (ho.unate j hj).resolve_left huj
    exact ⟨fun A ha _ _ hm => (hup i hi A ha).1 ((hd A ha).1 hm),
      fun A ha _ _ hm => (hup i hi A ha).2 ((hd A ha).2 hm)⟩
  exact ⟨U,ho,hr,hup,fun i hi j hj hn => (hh i hi j hj hn).1,
    fun i hi j hj hn => (hh i hi j hj hn).2⟩

structure TopPoints (s : ℕ) (V H : Edge) (T : Table) : Prop where
  sub : H ⊆ V
  inc : ∀ i ∈ H, T.Up V i
  size : #H ≤ s
  dichotomy : (#H = s ∧ Head V H T.B ∧ Head V H T.K) ∨ ∀ i ∈ V, i ∉ H → T.Down V i

theorem top_optimum (h : Optimum (s+1) V T) :
    ∃ U H, Optimum (s+1) V U ∧ ratio (s+1) V U = ratio (s+1) V T ∧ TopPoints s V H U := by
  classical
  let L := V.filter (T.Up V)
  by_cases hh : s ≤ #L
  · obtain ⟨H,hH,hc⟩ := exists_subset_card_eq hh
    have hv := hH.trans (filter_subset ..)
    obtain ⟨U,ho,hr,hi,hb,hk⟩ := sorted_optimum h hv (fun _ hi => (mem_filter.mp (hH hi)).2)
    exact ⟨U,H,ho,hr,⟨hv,hi,hc.le,.inl ⟨hc,hb,hk⟩⟩⟩
  exact ⟨T,L,h,rfl,⟨filter_subset ..,fun _ hi => (mem_filter.mp hi).2,(le_of_not_ge hh),
    .inr fun i hi hl => (h.unate i hi).resolve_left fun hu => hl (mem_filter.mpr ⟨hi,hu⟩)⟩⟩

theorem choose_top (hs : 3 ≤ s) (h : ¬Upper (s+1)) :
    ∃ e : Extremal (s+1), ∃ H : ℕ → Edge, ∀ n, TopPoints s (e.ground n) (H n) (e.original n) := by
  obtain ⟨e⟩ := choose_extremal (by omega) h
  choose T H ho hr hh using fun n => top_optimum (e.opt n)
  have he : (fun n => ratio (s+1) (e.ground n) (T n)) =
      (fun n => ratio (s+1) (e.ground n) (e.original n)) := funext hr
  have h₁ (n) : odds (s+1) < ratio (s+1) (e.ground n) (T n) := by rw [hr]; exact e.exceeds n
  refine ⟨⟨e.ground,T,e.aux,e.event,ho,h₁,e.disjoint,e.trigger,?_,e.adjusted⟩,H,hh⟩
  rw [he]; exact e.optimal

end
end FixT
