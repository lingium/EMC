module

public import FixT.Direction

/-! A protected coordinate keeps priority over both children of any split. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {P : Edge → Prop} {i j h l : ℕ} {V H A : Edge} {T : Table}

def Priority (V : Edge) (P : Edge → Prop) (h l : ℕ) : Prop :=
  ∀ A ⊆ V, h ∉ A → l ∉ A → P (insert l A) → P (insert h A)

def Head (V H : Edge) (P : Edge → Prop) :=
  ∀ h ∈ H, ∀ l ∈ V, l ∉ H → Priority V P h l

theorem Priority.split_other (hp : Priority V P h l)
    (hi : i ∈ V) (hj : j ∉ V) (hhi : h ≠ i) (hhj : h ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) : Priority (insert j V) (splitP i j P) h l := by
  intro A ha hh hl
  have hij := ne_of_mem_of_not_mem hi hj
  have he := (erase_subset i _).trans (erase_sub ha)
  rw [split_comm hij hli hlj,split_comm hij hhi hhj,splitP_eq hij,splitP_eq hij]
  have hh' := notMem_mono ((erase_subset i _).trans (erase_subset j A)) hh
  have hl' := notMem_mono ((erase_subset i _).trans (erase_subset j A)) hl
  have h₀ := hp _ he hh' hl'
  have h₁ := hp _ (insert_subset hi he) (by simp [hhi,hh]) (by simp [hli,hl])
  unfold sortBits
  tauto

theorem Priority.split_left (hp : Priority V P h i)
    (hu : ∀ X ⊆ V, P X → P (insert h X))
    (hi : i ∈ V) (hj : j ∉ V) (hhi : h ≠ i) (hhj : h ≠ j) :
    Priority (insert j V) (splitP i j P) h i := by
  intro A ha hh hai
  have hij := ne_of_mem_of_not_mem hi hj
  have he := erase_sub ha
  have hh' := notMem_mono (erase_subset j A) hh
  have hi' := notMem_mono (erase_subset j A) hai
  have h₀ := hp _ he hh' hi'
  have h₁ := hu _ he
  have h₂ := hu _ (insert_subset hi he)
  rw [split_comm hij hhi hhj,splitP_eq hij,splitP_eq hij,
    erase_insert_of_ne hij,erase_insert hi',erase_eq_of_notMem hi']
  simp only [sortBits,mem_insert,hij.symm,hai]
  tauto

theorem Priority.split_right (hp : Priority V P h i)
    (hu : ∀ X ⊆ V, P X → P (insert h X))
    (hi : i ∈ V) (hj : j ∉ V) (hhi : h ≠ i) (hhj : h ≠ j) :
    Priority (insert j V) (splitP i j P) h j := by
  intro A ha hh haj
  have hij := ne_of_mem_of_not_mem hi hj
  have he := (erase_subset i _).trans (erase_sub ha)
  rw [erase_eq_of_notMem haj] at he
  have h₀ := hp _ he (notMem_mono (erase_subset ..) hh) (notMem_erase i A)
  have h₁ := hu _ he
  have h₂ := hu _ (insert_subset hi he)
  rw [split_comm hij hhi hhj,splitP_eq hij,splitP_eq hij,erase_insert haj,erase_eq_of_notMem haj]
  simp only [sortBits,mem_insert,hij,haj]
  tauto

theorem Head.split (hp : Head V H P) (hu : IncreasingOn V H P)
    (hi : i ∈ V) (hj : j ∉ V) (hiH : i ∉ H) (hH : H ⊆ V) :
    Head (insert j V) H (splitP i j P) := by
  intro h hh l hl hnl
  have hh' := ne_of_mem_of_not_mem hh hiH
  have hhj := ne_of_mem_of_not_mem (hH hh) hj
  have hi' := hp h hh i hi hiH
  have hu' : ∀ X ⊆ V, P X → P (insert h X) := fun _ hx => hu _ hx h hh
  by_cases hli : l = i
  · subst l; exact hi'.split_left hu' hi hj hh' hhj
  by_cases hlj : l = j
  · subst l; exact hi'.split_right hu' hi hj hh' hhj
  exact (hp h hh l ((mem_insert.mp hl).resolve_left hlj) hnl).split_other hi hj hh' hhj hli hlj

end
end FixT
