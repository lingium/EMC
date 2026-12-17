module

public import FixT.MergeAll

/-! Shifting two increasing coordinates preserves the remaining directions. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {P : Edge → Prop} {V A : Edge} {i j k t : ℕ} {T : Table}

theorem exchange_ins (i j k : ℕ) (A : Edge) :
    exchange i j (insert k A) = insert (Equiv.swap i j k) (exchange i j A) := by
  simp [exchange,map_insert]

theorem prefer_inc (hi : i ∈ V) (hj : j ∈ V) (ha : A ⊆ V)
    (hu : ∀ A ⊆ V, P A → P (insert i A)) (hv : ∀ A ⊆ V, P A → P (insert j A)) :
    prefer i j P A → prefer i j P (insert i A) ∧ prefer i j P (insert j A) := by
  have he := exchange_sub hi hj ha
  have h₁ := hu A ha
  have h₂ := hv A ha
  have h₃ := hu _ he
  have h₄ := hv _ he
  simp only [prefer,exchange_ins,Equiv.swap_apply_left,Equiv.swap_apply_right]
  by_cases h : i ∈ A
  · simp only [mem_insert,h,or_true,ite_true]
    tauto
  split_ifs <;> tauto

theorem prefer_other
    (hki : k ≠ i) (hkj : k ≠ j) :
    (P A → P (insert k A)) → (P (exchange i j A) → P (insert k (exchange i j A))) →
      prefer i j P A → prefer i j P (insert k A) := by
  simp only [prefer,mem_insert,hki.symm,false_or,exchange_ins,Equiv.swap_apply_of_ne_of_ne hki hkj]
  split <;> tauto

theorem prefer_other_down (hki : k ≠ i) (hkj : k ≠ j) :
    (P (insert k A) → P A) → (P (insert k (exchange i j A)) → P (exchange i j A)) →
      prefer i j P (insert k A) → prefer i j P A := by
  simp only [prefer,mem_insert,hki.symm,false_or,exchange_ins,Equiv.swap_apply_of_ne_of_ne hki hkj]
  split <;> tauto

theorem Standard.prefer (h : Standard t V T) (hi : i ∈ V) (hj : j ∈ V)
    (hui : T.Up V i) (huj : T.Up V j) :
    Standard t V (T.prefer i j) ∧ Oriented t V T (T.prefer i j) := by
  have hl := h.legal.prefer h.nested hi hj
  have hn : Below V (T.prefer i j).K (T.prefer i j).B := by
    intro A ha
    have h₁ := h.nested _ ha
    have h₂ := h.nested _ (exchange_sub hi hj ha)
    simp only [Table.prefer,FixT.prefer]
    split <;> tauto
  have hu (k) (_hk : k ∈ V) (hup : T.Up V k) : (T.prefer i j).Up V k := by
    intro A ha
    have hB := prefer_inc (P := T.B) hi hj ha (fun X hx => (hui X hx).1) (fun X hx => (huj X hx).1)
    have hK := prefer_inc (P := T.K) hi hj ha (fun X hx => (hui X hx).2) (fun X hx => (huj X hx).2)
    by_cases h₁ : k = i
    · subst k; exact ⟨fun hb => (hB hb).1,fun ht => (hK ht).1⟩
    by_cases h₂ : k = j
    · subst k; exact ⟨fun hb => (hB hb).2,fun ht => (hK ht).2⟩
    have hh := hup _ (exchange_sub hi hj ha)
    exact ⟨prefer_other h₁ h₂ (hup A ha).1 hh.1,prefer_other h₁ h₂ (hup A ha).2 hh.2⟩
  have hd (k) (hk : k ∈ V) (hneg : ¬ T.Up V k) : (T.prefer i j).Down V k := by
    have h₁ : k ≠ i := by rintro rfl; contradiction
    have h₂ : k ≠ j := by rintro rfl; contradiction
    have he := (h.unate k hk).resolve_left hneg
    intro A ha
    have hh := he _ (exchange_sub hi hj ha)
    exact ⟨prefer_other_down h₁ h₂ (he A ha).1 hh.1,prefer_other_down h₁ h₂ (he A ha).2 hh.2⟩
  refine ⟨⟨hl,hn,?_,fun k hk => (em (T.Up V k)).imp (hu k hk) (hd k hk)⟩,⟨hl,hn,hu,hd⟩⟩
  intro A ha k hk hK
  by_cases h₁ : k = i
  · subst k; exact (hu i hi hui A ha).1 (hn A ha hK)
  by_cases h₂ : k = j
  · subst k; exact (hu j hj huj A ha).1 (hn A ha hK)
  have h₃ := h.extend _ ha k hk
  have h₄ := h.extend _ (exchange_sub hi hj ha) k hk
  simp only [Table.prefer,FixT.prefer,mem_insert,Ne.symm h₁,false_or,exchange_ins,
    Equiv.swap_apply_of_ne_of_ne h₁ h₂] at hK ⊢
  split_ifs at * <;> tauto

end
end FixT
