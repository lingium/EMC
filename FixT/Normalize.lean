module

public import FixT.Priority

/-! Reduction to tables with a fixed direction on each coordinate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {P : Edge → Prop} {i j t : ℕ} {V H A : Edge} {T : Table}

@[simp] theorem exchange_twice (i j : ℕ) (A : Edge) : exchange i j (exchange i j A) = A := by
  ext; simp [exchange]

theorem bern_exchange (hi : i ∈ V) (hj : j ∈ V) (z : ℝ) (f : Edge → ℝ) :
    bern z V (fun A => f (exchange i j A)) = bern z V f := by
  have hm {A : Edge} (ha : A ∈ V.powerset) : exchange i j A ∈ V.powerset :=
    mem_powerset.mpr ((map_subset_map.mpr (mem_powerset.mp ha)).trans_eq (ground_swap hi hj))
  refine sum_bij' (fun A _ => exchange i j A) (fun A _ => exchange i j A)
    (fun _ ha => hm ha) (fun _ ha => hm ha) (fun _ _ => exchange_twice ..)
    (fun _ _ => exchange_twice ..) ?_
  intro A _
  simp only [LargeKT.Bridge.weight,exchange,card_map]

theorem prefer_sum (i j : ℕ) (P : Edge → Prop) (A : Edge) :
    flag (prefer i j P A) + flag (prefer i j P (exchange i j A)) =
      flag (P A) + flag (P (exchange i j A)) := by
  have hi : i ∈ exchange i j A ↔ j ∈ A := by simp [exchange]
  by_cases h : i ∈ A ↔ j ∈ A
  · rw [exchange_fixes h]
    simp [prefer,exchange_fixes h]
  by_cases ha : i ∈ A <;> by_cases hb : j ∈ A
  · exact (h (iff_of_true ha hb)).elim
  · rw [prefer,prefer,ite_eq_left ha,ite_eq_right (mt hi.mp hb),exchange_twice]
    by_cases h₁ : P A <;> by_cases h₂ : P (exchange i j A) <;> simp [h₁,h₂,flag]
  · rw [prefer,prefer,ite_eq_right ha,ite_eq_left (hi.mpr hb),exchange_twice]
    by_cases h₁ : P A <;> by_cases h₂ : P (exchange i j A) <;> simp [h₁,h₂,flag]
  · exact (h (iff_of_false ha hb)).elim

theorem prob_prefer (hi : i ∈ V) (hj : j ∈ V) (t : ℕ) (P : Edge → Prop) :
    prob t V (prefer i j P) = prob t V P := by
  have h := bern_congr (p := p t) (U := V) (fun A _ => prefer_sum i j P A)
  rw [bern_add,bern_add,bern_exchange hi hj _ (fun X => flag (prefer i j P X)),
    bern_exchange hi hj _ (fun X => flag (P X))] at h
  unfold prob
  linarith only [h]

theorem prob_split (hi : i ∈ V) (hj : j ∉ V) (t : ℕ) (P : Edge → Prop) :
    prob t (insert j V) (splitP i j P) = prob t V P := by
  rw [show splitP i j P = prefer i j (fun X => P (X.erase j)) from rfl,
    prob_prefer (mem_insert_of_mem hi) (mem_insert_self ..), prob, prob, bern_insert hj]
  apply bern_congr
  intro A ha
  have h := notMem_mono ha hj
  rw [erase_insert h,erase_eq_of_notMem h]
  ring

theorem prob_avoid_split (hi : i ∈ V) (hj : j ∉ V) (hiH : i ∉ H) (hjH : j ∉ H)
    (t : ℕ) (P : Edge → Prop) :
    prob t (insert j V) (fun A => splitP i j P A ∧ Disjoint A H) =
      prob t V (fun A => P A ∧ Disjoint A H) := by
  rw [← prob_split hi hj t (fun A => P A ∧ Disjoint A H)]
  congr 1
  funext A
  apply propext
  have he : Disjoint ((A.erase j).erase i) H ↔ Disjoint A H := by
    simp only [disjoint_left,mem_erase]
    grind
  rw [splitP_eq (ne_of_mem_of_not_mem hi hj),splitP_eq (ne_of_mem_of_not_mem hi hj),
    disjoint_insert_left, he]
  unfold sortBits
  tauto

/-- Preserve the distribution of both levels and the mass of positive rows
missing a protected head. No bound on the dimension is needed. -/
theorem normalize {R : Edge} (h : T.Legal V t) (hn : Below V T.K T.B)
    (he : T.Extends V) (hH : H ⊆ V) (hr : R ⊆ V) (hrh : Disjoint R H)
    (hB : Head V H T.B) (hK : Head V H T.K) (hup : ∀ i ∈ H, T.Up V i)
    (hd : ∀ i ∈ V, i ∉ R → T.Up V i ∨ T.Down V i) :
    ∃ W : Edge, ∃ U : Table, V ⊆ W ∧ U.Legal W t ∧ Below W U.K U.B ∧ U.Extends W ∧
      U.Unate W ∧ prob t W U.B = prob t V T.B ∧ prob t W U.K = prob t V T.K ∧
      prob t W (fun A => U.B A ∧ Disjoint A H) = prob t V (fun A => T.B A ∧ Disjoint A H) ∧
      Head W H U.B ∧ Head W H U.K ∧ (∀ i ∈ H, U.Up W i) := by
  induction R using Finset.induction_on generalizing V T with
  | empty =>
    exact ⟨V,T,Subset.refl _,h,hn,he,fun i hi => hd i hi (notMem_empty _),
      rfl,rfl,rfl,hB,hK,hup⟩
  | @insert i R hi ih =>
    have hiv := hr (mem_insert_self ..)
    have hiH := disjoint_left.mp hrh (mem_insert_self ..)
    obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset V
    have hij := ne_of_mem_of_not_mem hiv hj
    have hvr : V ⊆ insert j V := subset_insert ..
    have hdir : ∀ l ∈ insert j V, l ∉ R →
        (T.splitAt i j).Up (insert j V) l ∨ (T.splitAt i j).Down (insert j V) l := by
      intro l hl hnl
      by_cases hli : l = i
      · subst l; exact .inl (T.split_up hij _)
      by_cases hlj : l = j
      · subst l; exact .inr (T.split_down hij _)
      exact (hd l ((mem_insert.mp hl).resolve_left hlj) (by simp [hli,hnl])).imp
        (fun h => h.split hiv hj hli hlj) (fun h => h.split hiv hj hli hlj)
    have hup' (l) (hl : l ∈ H) := (hup l hl).split hiv hj (ne_of_mem_of_not_mem hl hiH)
      (ne_of_mem_of_not_mem (hH hl) hj)
    obtain ⟨W,U,hW,hU,hu,he',hud,hb,hk,ha,hh⟩ := ih (h.splitAt hn hiv hj)
      (hn.split hiv hj) (he.split hn hiv hj) (hH.trans hvr)
      (((subset_insert ..).trans hr).trans hvr) (hrh.mono_left (subset_insert ..))
      (hB.split (fun _ ha l hl => (hup l hl _ ha).1) hiv hj hiH hH)
      (hK.split (fun _ ha l hl => (hup l hl _ ha).2) hiv hj hiH hH) hup' hdir
    refine ⟨W,U,hvr.trans hW,hU,hu,he',hud,hb.trans (prob_split hiv hj t T.B),
      hk.trans (prob_split hiv hj t T.K), ha.trans
        (prob_avoid_split hiv hj hiH (notMem_mono hH hj) t T.B), hh⟩

end
end FixT
