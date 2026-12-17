module

public import FixT.Split

/-! Coordinate directions, the one-step extension property, and level probabilities. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT
noncomputable section
variable {P Q : Edge → Prop} {i j l t : ℕ} {V A : Edge} {T : Table}

def Below (V : Edge) (P Q : Edge → Prop) := ∀ A ⊆ V, P A → Q A

theorem Below.split (h : Below V P Q) (hi : i ∈ V) (hj : j ∉ V) :
    Below (insert j V) (splitP i j P) (splitP i j Q) := by
  intro A ha
  have hij := ne_of_mem_of_not_mem hi hj
  rw [splitP_eq hij,splitP_eq hij]
  have he := (erase_subset i _).trans (erase_sub ha)
  have h₀ := h _ he
  have h₁ := h _ (insert_subset hi he)
  unfold sortBits
  tauto

theorem split_up (hij : i ≠ j) (P : Edge → Prop) (A : Edge) :
    splitP i j P A → splitP i j P (insert i A) := by
  rw [splitP_eq hij,splitP_eq hij, erase_insert_of_ne hij,erase_insert_eq_erase]
  simp only [sortBits,mem_insert,hij.symm]
  tauto

theorem split_down (hij : i ≠ j) (P : Edge → Prop) (A : Edge) :
    splitP i j P (insert j A) → splitP i j P A := by
  rw [splitP_eq hij,splitP_eq hij,erase_insert_eq_erase]
  simp only [sortBits,mem_insert,hij]
  tauto

theorem split_comm (hij : i ≠ j) (hl : l ≠ i) (hl' : l ≠ j) (P : Edge → Prop) (A : Edge) :
    splitP i j P (insert l A) ↔ splitP i j (fun Y => P (insert l Y)) A := by
  rw [splitP_eq hij,splitP_eq hij,erase_insert_of_ne hl',erase_insert_of_ne hl,insert_comm i l]
  simp [hl.symm,hl'.symm]

theorem Table.split_up (hij : i ≠ j) (T : Table) (V : Edge) : (T.splitAt i j).Up V i :=
  fun A _ => ⟨FixT.split_up hij T.B A,FixT.split_up hij T.K A⟩

theorem Table.split_down (hij : i ≠ j) (T : Table) (V : Edge) : (T.splitAt i j).Down V j :=
  fun A _ => ⟨FixT.split_down hij T.B A,FixT.split_down hij T.K A⟩

theorem Table.Up.split (h : T.Up V l) (hi : i ∈ V) (hj : j ∉ V) (hl : l ≠ i)
    (hl' : l ≠ j) : (T.splitAt i j).Up (insert j V) l := by
  have h₁ : Below V T.B (fun A => T.B (insert l A)) := fun A ha => (h A ha).1
  have h₂ : Below V T.K (fun A => T.K (insert l A)) := fun A ha => (h A ha).2
  have he := split_comm (ne_of_mem_of_not_mem hi hj) hl hl'
  exact fun A ha => ⟨fun hx => (he T.B A).mpr (h₁.split hi hj A ha hx),
    fun hx => (he T.K A).mpr (h₂.split hi hj A ha hx)⟩

theorem Table.Down.split (h : T.Down V l) (hi : i ∈ V) (hj : j ∉ V) (hl : l ≠ i)
    (hl' : l ≠ j) : (T.splitAt i j).Down (insert j V) l := by
  have h₁ : Below V (fun A => T.B (insert l A)) T.B := fun A ha => (h A ha).1
  have h₂ : Below V (fun A => T.K (insert l A)) T.K := fun A ha => (h A ha).2
  have he := split_comm (ne_of_mem_of_not_mem hi hj) hl hl'
  exact fun A ha => ⟨fun hx => h₁.split hi hj A ha ((he T.B A).mp hx),
    fun hx => h₂.split hi hj A ha ((he T.K A).mp hx)⟩

def Table.Extends (T : Table) (V : Edge) : Prop :=
  ∀ A ⊆ V, ∀ i ∈ V, T.K A → T.B (insert i A)

theorem Table.Extends.split (h : T.Extends V) (hn : Below V T.K T.B)
    (hi : i ∈ V) (hj : j ∉ V) : (T.splitAt i j).Extends (insert j V) := by
  intro A ha l hl hk
  have hij := ne_of_mem_of_not_mem hi hj
  by_cases he : l = i
  · subst l
    exact ((T.split_up hij _ A ha).1) (hn.split hi hj A ha hk)
  by_cases he' : l = j
  · subst l
    change splitP i j T.K A at hk
    change splitP i j T.B (insert j A)
    rw [splitP_eq hij] at hk
    rw [splitP_eq hij,erase_insert_eq_erase]
    have hs := (erase_subset i _).trans (erase_sub ha)
    have h₀ := hn _ hs
    have h₁ := hn _ (insert_subset hi hs)
    have h₂ := h _ hs i hi
    simp only [sortBits,mem_insert,hij] at hk ⊢
    tauto
  have hh : Below V T.K (fun A => T.B (insert l A)) :=
    fun X hx => h X hx l ((mem_insert.mp hl).resolve_left he')
  exact (split_comm hij he he' T.B A).mpr (hh.split hi hj A ha hk)

end
end FixT
