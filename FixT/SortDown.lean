module

public import FixT.Selection

/-! A simultaneous two-block compression for an upper-bound counterexample.
The top s increasing points and one last decreasing point are designated
before maximizing the integer potential. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

variable {s t i j : ℕ} {V H A : Edge} {T U : Table} {P : Edge → Prop}

theorem prefer_dec (hi : i ∈ V) (hj : j ∈ V) (ha : A ⊆ V)
    (hu : ∀ A ⊆ V, P (insert i A) → P A) (hv : ∀ A ⊆ V, P (insert j A) → P A) :
    (prefer i j P (insert i A) → prefer i j P A) ∧
      (prefer i j P (insert j A) → prefer i j P A) := by
  have he := exchange_sub hi hj ha
  have h₁ := hu A ha
  have h₂ := hv A ha
  have h₃ := hu _ he
  have h₄ := hv _ he
  simp only [prefer,exchange_ins,Equiv.swap_apply_left,Equiv.swap_apply_right]
  by_cases h : i ∈ A
  · simp only [mem_insert,h,or_true,ite_true];tauto
  by_cases h' : j ∈ A
  · have hne := ne_of_mem_of_not_mem h' h
    have hfix := exchange_fixes (A := insert i A) (i := i) (j := j) (by simp [h'])
    rw [exchange_ins,Equiv.swap_apply_left] at hfix
    rw [hfix] at h₄ ⊢
    simp only [h,mem_insert,hne.symm,false_or,true_or,ite_false,ite_true]
    tauto
  have hid := exchange_fixes (iff_of_false h h')
  rw [hid] at h₃ h₄ ⊢
  simp only [h,mem_insert,ite_false]
  split_ifs <;> tauto

theorem prefer_extends (he : T.Extends V) (hi : i ∈ V) (hj : j ∈ V) :
    (T.prefer i j).Extends V := by
  intro A ha k hk ht
  have h₁ := he A ha i hi
  have h₂ := he A ha j hj
  have h₃ := he _ (exchange_sub hi hj ha) i hi
  have h₄ := he _ (exchange_sub hi hj ha) j hj
  have h₅ := he _ ha k hk
  have h₆ := he _ (exchange_sub hi hj ha) k hk
  simp only [Table.prefer,FixT.prefer,exchange_ins] at ht ⊢
  by_cases hki : k = i
  · subst k; simp only [mem_insert_self,ite_true,Equiv.swap_apply_left]
    split at ht <;> tauto
  by_cases hkj : k = j
  · subst k
    rw [Equiv.swap_apply_right]
    simp only [mem_insert, Ne.symm hki,false_or]
    split_ifs at * <;> tauto
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  simp only [mem_insert, Ne.symm hki,false_or]
  split_ifs at * <;> tauto

theorem orient_prefer (h : Oriented t V T U) (he : U.Extends V)
    (hi : i ∈ V) (hj : j ∈ V) (hsame : T.Up V i ↔ T.Up V j) :
    Oriented t V T (U.prefer i j) ∧ (U.prefer i j).Extends V := by
  refine ⟨⟨h.legal.prefer h.nest hi hj,?_,?_,?_⟩,prefer_extends he hi hj⟩
  · intro A ha
    have h₁ := h.nest _ ha
    have h₂ := h.nest _ (exchange_sub hi hj ha)
    simp only [Table.prefer,prefer]
    split <;> tauto
  · intro k hk hp A ha
    by_cases hh : k = i ∨ k = j
    · have hu : T.Up V i := by rcases hh with rfl|rfl;exact hp;exact hsame.mpr hp
      have h₁ := h.inc i hi hu
      have h₂ := h.inc j hj (hsame.mp hu)
      have hB := prefer_inc (P := U.B) hi hj ha (fun _ hx => (h₁ _ hx).1) (fun _ hx => (h₂ _ hx).1)
      have hK := prefer_inc (P := U.K) hi hj ha (fun _ hx => (h₁ _ hx).2) (fun _ hx => (h₂ _ hx).2)
      rcases hh with rfl|rfl
      · exact ⟨fun hb => (hB hb).1,fun hu => (hK hu).1⟩
      · exact ⟨fun hb => (hB hb).2,fun hu => (hK hu).2⟩
    obtain ⟨hki,hkj⟩ := not_or.mp hh
    have h₁ := h.inc k hk hp A ha
    have h₂ := h.inc k hk hp _ (exchange_sub hi hj ha)
    exact ⟨prefer_other hki hkj h₁.1 h₂.1,prefer_other hki hkj h₁.2 h₂.2⟩
  · intro k hk hp A ha
    by_cases hh : k = i ∨ k = j
    · have hu : ¬T.Up V i := by rcases hh with rfl|rfl;exact hp;exact mt hsame.mp hp
      have h₁ := h.dec i hi hu
      have h₂ := h.dec j hj (mt hsame.mpr hu)
      have hB := prefer_dec (P := U.B) hi hj ha (fun _ hx => (h₁ _ hx).1) (fun _ hx => (h₂ _ hx).1)
      have hK := prefer_dec (P := U.K) hi hj ha (fun _ hx => (h₁ _ hx).2) (fun _ hx => (h₂ _ hx).2)
      rcases hh with rfl|rfl
      · exact ⟨hB.1,hK.1⟩
      · exact ⟨hB.2,hK.2⟩
    obtain ⟨hki,hkj⟩ := not_or.mp hh
    have h₁ := h.dec k hk hp A ha
    have h₂ := h.dec k hk hp _ (exchange_sub hi hj ha)
    exact ⟨prefer_other_down hki hkj h₁.1 h₂.1,prefer_other_down hki hkj h₁.2 h₂.2⟩

theorem Oriented.standard (h : Oriented t V T U) (he : U.Extends V) : Standard t V U :=
  ⟨h.legal,h.nest,he,fun k hk => (em (T.Up V k)).imp (h.inc k hk) (h.dec k hk)⟩

def LastPoint (V : Edge) (T : Table) :=
  (∀ i ∈ V, T.Up V i) ∨ ∃ j ∈ V, T.Down V j ∧ ∀ i ∈ V, i ≠ j →
    Priority V T.B i j ∧ Priority V T.K i j

end
end FixT
