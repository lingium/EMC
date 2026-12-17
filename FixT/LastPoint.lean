module

public import FixT.Sorted

/-! After the independent thinning a last original coordinate still
maximizes both downward jumps. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {V U : Edge} {T : Table} {P : Edge → Prop} {i j s : ℕ}

theorem LastPoint.gate (h : LastPoint V T) (hd : Disjoint V U) (hp : IncreasingOn U U P) :
    LastPoint (V ∪ U) (T.gate V U P) := by
  rcases h with h|⟨j,hj,hdown,h⟩
  · exact .inl fun k hk => (mem_union.mp hk).elim (fun hh => gate_up hd hh (h k hh))
      (fun hh => gate_fresh hd hh hp)
  have hj' := (gate_original (P := P) hd hj).2 hdown
  refine .inr ⟨j,mem_union_left _ hj,hj',?_⟩
  intro k hk hne
  rcases mem_union.mp hk with hi|hi
  · refine ⟨?_,gate_priority hd hi hj (h k hi hne).2 P⟩
    intro A _ ha hb
    simp only [Table.gate,insert_inter_of_mem hi,insert_inter_of_mem hj]
    exact (h k hi hne).1 _ (inter_subset_right ..)
      (notMem_mono (inter_subset_left ..) ha) (notMem_mono (inter_subset_left ..) hb)
  exact opposite_priority (gate_fresh hd hi hp) hj'

theorem section_comparison (hs : 3 ≤ s) (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j)
    (h : Priority V P i j) :
    prob (s+1) (V.erase j) (fun A => P (insert j A)) ≤
      prob (s+1) (V.erase i) (fun A => P (insert i A)) := by
  let W := (V.erase i).erase j
  have he : insert i W = V.erase j := by unfold W; rw [erase_right_comm,
    insert_erase (mem_erase.mpr ⟨hne,hi⟩)]
  have he' : insert j W = V.erase i := insert_erase (mem_erase.mpr ⟨hne.symm,hj⟩)
  have h₁ : i ∉ W := notMem_mono (erase_subset ..) (notMem_erase i V)
  have h₂ : j ∉ W := notMem_erase j _
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  rw [prob,prob,← he,← he',bern_insert h₁,bern_insert h₂]
  refine bern_le hz.le hz'.le fun A ha => ?_
  rw [insert_comm j i]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (flag_mono (h A (ha.trans ((erase_subset ..).trans (erase_subset ..))) (notMem_mono ha h₁)
      (notMem_mono ha h₂))) (sub_nonneg.mpr hz'.le)) le_rfl

theorem down_b_mean (hs : 3 ≤ s) (hi : i ∈ V) (hd : T.Down V i) :
    prob (s+1) (V.erase i) (fun A => T.B (insert i A)) =
      prob (s+1) V T.B - T.eta (s+1) V i := by
  have hq : q (s+1) = 1-p (s+1) := by linarith [(probs (show 3 ≤ s+1 by omega)).2.2]
  have hh : prob (s+1) (V.erase i) T.B =
      prob (s+1) (V.erase i) (fun A => T.B (insert i A)) + prob (s+1) (V.erase i) (T.dropLow i) := by
    unfold prob
    rw [← bern_add]
    apply bern_congr
    intro A ha
    by_cases h : T.B (insert i A)
    · simp [Table.dropLow,h,(hd _ (ha.trans (erase_subset ..))).1 h,flag]
    by_cases h' : T.B A <;> simp [Table.dropLow,h,h',flag]
  unfold prob at *
  conv_rhs => lhs; rw [← insert_erase hi,bern_insert (notMem_erase i V),bern_add,bern_mul,bern_mul,hh]
  rw [Table.eta,hq,prob]
  ring

theorem last_peak (hs : 3 ≤ s) (hl : LastPoint V T) (hp : 0 < T.peak s V) :
    ∃ j ∈ V, T.Down V j ∧ T.peak s V = T.downSize s V j ∧
      ∀ i ∈ V, T.Down V i → T.eta (s+1) V i ≤ T.eta (s+1) V j := by
  obtain ⟨k,hk,hdk,he⟩ := (T.peak_cases s V).resolve_left hp.ne'
  rcases hl with h|⟨j,hj,hd,h⟩
  · obtain ⟨hb,hη⟩ := both_directions (h k hk) (s+1)
    rw [he,Table.downSize,hb,hη,mul_zero,zero_add] at hp
    exact (lt_irrefl _ hp).elim
  have hη (l) (hl : l ∈ V) (hld : T.Down V l) : T.eta (s+1) V l ≤ T.eta (s+1) V j := by
    by_cases he : l = j
    · subst l;exact le_rfl
    have hh := section_comparison hs hl hj he (h l hl he).1
    rw [down_b_mean hs hj hd,down_b_mean hs hl hld] at hh
    linarith only [hh]
  refine ⟨j,hj,hd,le_antisymm ?_ (Table.peak_max hj hd _),hη⟩
  by_cases hne : k = j
  · subst k;exact he.le
  have hh := section_comparison hs hk hj hne (h k hk hne).2
  change bern _ _ (T.keep j) ≤ bern _ _ (T.keep k) at hh
  rw [hd.keep_mean hs hj,hdk.keep_mean hs hk] at hh
  rw [he,Table.downSize,Table.downSize]
  exact add_le_add (by linarith only [hh]) (mul_le_mul_of_nonneg_left (hη k hk hdk) (odds_pos hs).le)

end
end FixT
