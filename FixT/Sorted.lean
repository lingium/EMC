module

public import FixT.SortDown

/-! Simultaneous head and tail selection among exact finite optimizers. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {s t : ℕ} {T U : Table} {V H : Edge}

theorem block_sorted (h : Optimum t V T) (hH : H ⊆ V) :
    ∃ U, Optimum t V U ∧ ratio t V U = ratio t V T ∧ Oriented t V T U ∧
      ∀ i ∈ H, ∀ j ∈ V, j ∉ H → (T.Up V i ↔ T.Up V j) →
        Priority V U.B i j ∧ Priority V U.K i j := by
  classical
  let P (U : Table) := Optimum t V U ∧ ratio t V U = ratio t V T ∧ Oriented t V T U
  let I := (range (#H*(#V.powerset+#V.powerset)+1)).filter fun k => ∃ U, P U ∧ potential V H U = k
  have hI (U) (hh : P U) : potential V H U ∈ I :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (potential_bound ..)),U,hh,rfl⟩
  have he : I.Nonempty := ⟨_,hI T ⟨h,rfl,h.toStandard.oriented⟩⟩
  obtain ⟨U,⟨ho,hr,hdir⟩,hmax⟩ := (mem_filter.mp (I.max'_mem he)).2
  refine ⟨U,ho,hr,hdir,?_⟩
  intro i hi j hj hj' hsame
  obtain ⟨h₁,h₂⟩ := orient_prefer hdir ho.extend (hH hi) hj hsame
  have hK : prob t V (U.prefer i j).K = prob t V U.K := prob_prefer (hH hi) hj ..
  have hD : prob t V (U.prefer i j).zero = prob t V U.zero := by
    rw [Table.zero_mass,Table.zero_mass]
    exact congrArg (1 - ·) (prob_prefer (hH hi) hj _ U.B)
  have hr' : ratio t V (U.prefer i j) = ratio t V U := by rw [ratio,ratio,hK,hD]
  have hp : P (U.prefer i j) :=
    ⟨⟨h₁.standard h₂,ho.positive.trans_eq hD.symm,fun _ hh => (ho.maximal _ hh).trans_eq hr'.symm⟩,
      hr'.trans hr,h₁⟩
  have hle := I.le_max' _ (hI _ hp)
  by_contra hf
  exact (potential_gain hH hi hj hj' (not_and_or.mp hf)).not_ge (hle.trans_eq hmax.symm)

theorem opposite_priority {i j : ℕ} (hu : T.Up V i) (hd : T.Down V j) :
    Priority V T.B i j ∧ Priority V T.K i j :=
  ⟨fun A ha _ _ hm => (hu A ha).1 ((hd A ha).1 hm),
    fun A ha _ _ hm => (hu A ha).2 ((hd A ha).2 hm)⟩

theorem sort_both (h : Optimum (s+1) V T) :
    ∃ U H, Optimum (s+1) V U ∧ ratio (s+1) V U = ratio (s+1) V T ∧
      TopPoints s V H U ∧ LastPoint V U := by
  classical
  let L := V.filter (T.Up V)
  let N := V \ L
  obtain ⟨H,hH,hc⟩ := exists_subset_card_eq (min_le_right s #L)
  have hv : H ⊆ V := hH.trans (filter_subset ..)
  have hu (i) (hi : i ∈ H) : T.Up V i := (mem_filter.mp (hH hi)).2
  obtain ⟨j,hj⟩ : ∃ j, N.Nonempty → j ∈ N := by
    by_cases hne : N.Nonempty
    · obtain ⟨j,hj⟩ := hne; exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun h => (hne h).elim⟩
  let D := H ∪ N.erase j
  have hd : D ⊆ V := union_subset hv ((erase_subset ..).trans (sdiff_subset ..))
  obtain ⟨U,ho,hr,hor,hm⟩ := block_sorted h hd
  have up (i) (hi : i ∈ H) := hor.inc i (hv hi) (hu i hi)
  have hneg (i) (hi : i ∈ N) : ¬ T.Up V i :=
    fun ht => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ht⟩)
  have top (i) (hi : i ∈ H) (k) (hk : k ∈ V) (hk' : k ∉ H) :
      Priority V U.B i k ∧ Priority V U.K i k := by
    by_cases ht : T.Up V k
    · have he : k ∉ D := fun hh => (mem_union.mp hh).elim hk' fun he =>
        hneg _ (mem_of_mem_erase he) ht
      exact hm i (mem_union_left _ hi) k hk he (iff_of_true (hu i hi) ht)
    exact opposite_priority (up i hi) (hor.dec _ hk ht)
  refine ⟨U,H,ho,hr,⟨hv,up,hc.le.trans (min_le_left ..),?_⟩,?_⟩
  · rcases le_total s #L with hl|hl
    · exact .inl ⟨hc.trans (min_eq_left hl),fun i hi k hk hn => (top i hi k hk hn).1,
        fun i hi k hk hn => (top i hi k hk hn).2⟩
    have hh := eq_of_subset_of_card_le hH (hc.trans (min_eq_right hl)).ge
    exact .inr fun i hi hni => hor.dec _ hi (fun h => hni (hh.symm ▸ mem_filter.mpr ⟨hi,h⟩))
  by_cases hn : N.Nonempty
  · have hj' := hj hn
    have hjV := (mem_sdiff.mp hj').1
    have hjD : j ∉ D := fun hh => (mem_union.mp hh).elim
      (fun h => (mem_sdiff.mp hj').2 (hH h)) (notMem_erase j N)
    have hdown := hor.dec j hjV (hneg j hj')
    refine .inr ⟨j,hjV,hdown,?_⟩
    intro i hi hne
    by_cases hup : T.Up V i
    · exact opposite_priority (hor.inc _ hi hup) hdown
    have hin : i ∈ N := mem_sdiff.mpr ⟨hi,fun h => hup (mem_filter.mp h).2⟩
    exact hm _ (mem_union_right _ (mem_erase.mpr ⟨hne,hin⟩)) _ hjV hjD
      (iff_of_false hup (hneg j hj'))
  left
  intro i hi
  exact hor.inc _ hi (Classical.byContradiction fun hup =>
    hn ⟨i,mem_sdiff.mpr ⟨hi,fun h => hup (mem_filter.mp h).2⟩⟩)

end
end FixT
