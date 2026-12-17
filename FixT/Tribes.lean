module

public import FixT.Gate

/-! Auxiliary monotone events of prescribed limiting density. Every pivotal
row contains all the other points of one designated block. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

variable {U V : Edge} {t N : ℕ}

def Trigger (N : ℕ) (U : Edge) (P : Edge → Prop) :=
  IncreasingOn U U P ∧ ∀ i ∈ U, ∃ W ⊆ U.erase i, #W = N ∧
    ∀ A ⊆ U.erase i, P (insert i A) → ¬P A → W ⊆ A

theorem fresh_block (V : Edge) (N : ℕ) : ∃ W : Edge, #W = N ∧ Disjoint W V := by
  refine ⟨Ico (V.sup id + 1) (V.sup id + 1 + N),by rw [Nat.card_Ico]; omega,?_⟩
  intro S hs hs' i hi
  have h₁ := (mem_Ico.mp (hs hi)).1
  have h₂ : i ≤ V.sup id := le_sup (f := id) (hs' hi)
  omega

theorem all_prob (t : ℕ) (U : Edge) : prob t U (fun X => U ⊆ X) = (p t)^#U := by
  rw [prob,bern,sum_eq_single_of_mem U (mem_powerset.mpr (Subset.refl _))]
  · simp [flag,LargeKT.Bridge.weight]
  intro A ha hne
  rw [flag_not _ (fun hh => hne (Subset.antisymm (mem_powerset.mp ha) hh)),mul_zero]

theorem trigger_union {P : Edge → Prop} (t : ℕ) (hd : Disjoint U V) :
    1 - prob t (U ∪ V) (fun A => P (A ∩ U) ∨ V ⊆ A) =
    (1-prob t U P)*(1-(p t)^#V) := by
  have hz (W : Edge) (f : Edge → Prop) :
      1-prob t W f = bern (p t) W (fun A => 1-flag (f A)) := by rw [bern_sub,bern_one]; rfl
  rw [← all_prob,hz,hz,hz,← bern_union_product hd]
  apply bern_congr
  intro A _
  by_cases h : P (A ∩ U) <;> by_cases h' : V ⊆ A <;> simp [flag,h,h',subset_inter_iff]

theorem Trigger.extend {P : Edge → Prop} (h : Trigger N U P) (hd : Disjoint U V)
    (hv : #V = N+1) :
    Trigger N (U ∪ V) (fun A => P (A ∩ U) ∨ V ⊆ A) := by
  constructor
  · intro A _ i hi ha
    rcases ha with ha | ha
    · left
      rcases mem_union.mp hi with hi | hi
      · rw [insert_inter_of_mem hi]
        exact h.1 _ (inter_subset_right ..) i hi ha
      · rwa [insert_inter_of_notMem (disjoint_right.mp hd hi)]
    · exact .inr (ha.trans (subset_insert ..))
  intro i hi
  rcases mem_union.mp hi with hui | hvi
  · obtain ⟨W,hw,hc,h₁⟩ := h.2 i hui
    refine ⟨W,hw.trans (erase_subset_erase _ subset_union_left),hc,?_⟩
    intro A _ hnew hold
    have h₀ : ¬P (A ∩ U) := fun hh => hold (.inl hh)
    have hn : i ∉ A := by
      intro hi
      rw [insert_eq_of_mem hi] at hnew
      exact hold hnew
    rcases hnew with hm | hm
    · rw [insert_inter_of_mem hui] at hm
      have ha' : A ∩ U ⊆ U.erase i :=
        fun _ hx => mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_inter.mp hx).1 hn,(mem_inter.mp hx).2⟩
      exact (h₁ _ ha' hm h₀).trans (inter_subset_left ..)
    · exact (hold (.inr fun j hj => (mem_insert.mp (hm hj)).resolve_left
        (ne_of_mem_of_not_mem hj (disjoint_left.mp hd hui)))).elim
  · refine ⟨V.erase i,erase_subset_erase _ subset_union_right,by rw [card_erase_of_mem hvi,hv]; omega,?_⟩
    intro A _ hnew hold
    rw [insert_inter_of_notMem (disjoint_right.mp hd hvi)] at hnew
    have hm := hnew.resolve_left fun hh => hold (.inl hh)
    exact fun _ hj => (mem_insert.mp (hm (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1

theorem tribes (V : Edge) (t N m : ℕ) : ∃ U : Edge, ∃ P : Edge → Prop,
    Disjoint V U ∧ Trigger N U P ∧ 1-prob t U P = (1-p t^(N+1))^m := by
  induction m with
  | zero => exact ⟨∅,fun _ => False,by simp,by simp [Trigger,IncreasingOn],by simp [prob,bern,flag]⟩
  | succ m ih =>
    obtain ⟨U,P,hu,hp,he⟩ := ih
    obtain ⟨W,hw,hd⟩ := fresh_block (V ∪ U) (N+1)
    obtain ⟨hdv,hdu⟩ := disjoint_union_left.mp hd.symm
    exact ⟨U ∪ W,_,disjoint_union_right.mpr ⟨hu,hdv⟩,hp.extend hdu hw,
      by rw [trigger_union t hdu,hw,he,pow_succ _ m]⟩

theorem tune {θ z : ℝ} (ht : 0 < θ) (hu : θ < 1) (hz : 0 < z) (hz' : z < 1) :
    ∃ m : ℕ, θ ≤ 1-(1-z)^m ∧ 1-(1-z)^m ≤ θ + z := by
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_pos.mpr hz').le
    (by linarith : 1-z < 1)
  have hex := (hl.eventually_lt_const (sub_pos.mpr hu)).exists
  let m := Nat.find hex
  have hm : (1-z)^m < 1-θ := Nat.find_spec hex
  have hm' : 1 ≤ m := Nat.pos_of_ne_zero fun h => by rw [h,pow_zero] at hm; linarith
  have hprev : 1-θ ≤ (1-z)^(m-1) :=
    le_of_not_gt (Nat.find_min hex (by omega : m-1 < m))
  have hp := pow_le_one₀ (sub_pos.mpr hz').le (show 1-z ≤ 1 by linarith) (n := m-1)
  refine ⟨m, by linarith,?_⟩
  rw [show (1-z)^m = (1-z)^(m-1)*(1-z) by rw [← pow_succ,Nat.sub_add_cancel hm']]
  linarith only [hprev,mul_le_mul_of_nonneg_right hp hz.le]

theorem trigger_sequence (ht : 3 ≤ t) {θ : ℝ} (hl : 0 < θ) (hu : θ < 1) (V : ℕ → Edge) :
    ∃ U : ℕ → Edge, ∃ P : ℕ → Edge → Prop,
      (∀ n, Disjoint (V n) (U n) ∧ Trigger n (U n) (P n)) ∧
      Converges (fun n => prob t (U n) (P n)) θ := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have h : p t < 1 := by linarith
  choose m hm using fun n : ℕ => tune hl hu (pow_pos hp (n+1))
    (pow_lt_one₀ hp.le h (by omega))
  choose U P hs using fun n => tribes (V n) t n (m n)
  refine ⟨U,P,fun n => ⟨(hs n).1,(hs n).2.1⟩,?_⟩
  have hlim : Converges (fun n : ℕ => p t ^ (n+1)) 0 := by
    simpa only [pow_succ,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le h).mul_const (p t)).mono_left
        (Ultrafilter.of_le atTop)
  have hlim' := hlim.const_add θ
  rw [add_zero] at hlim'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun n => by linarith only [(hs n).2.2,(hm n).1])
    (fun n => by linarith only [(hs n).2.2,(hm n).2])

theorem Trigger.small {P : Edge → Prop} (ht : 3 ≤ t) (h : Trigger N U P)
    {i : ℕ} (hi : i ∈ U) :
    prob t (U.erase i) (fun A => P (insert i A) ∧ ¬ P A) ≤ (p t)^N := by
  obtain ⟨W,hw,hc,hh⟩ := h.2 i hi
  have hle := prob_mono ht (V := U.erase i) (Q := fun A => W ⊆ A ∩ W)
    (P := fun A => P (insert i A) ∧ ¬P A)
    (fun _ ha hp => subset_inter (hh _ ha hp.1 hp.2) (Subset.refl _))
  rw [← hc, ← all_prob]
  unfold prob
  rw [← bern_marginal hw]
  exact hle

end
end FixT
