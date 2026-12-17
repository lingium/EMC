module

public import FixT.Compression

/-! Maximize an integer potential among optimal tables on the same ground.
Only the positions inside and outside the chosen head have to be compared. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

variable {V H A : Edge} {T : Table} {i j t : ℕ} {P : Edge → Prop}

def hit (h : ℕ) (P : Edge → Prop) (A : Edge) := if h ∈ A then bonus (P A) else 0
def totalHit (V : Edge) (h : ℕ) (P : Edge → Prop) := ∑ A ∈ V.powerset, hit h P A
def potential (V H : Edge) (T : Table) := ∑ h ∈ H, (totalHit V h T.B + totalHit V h T.K)

theorem hit_exchange (hi : i ∈ V) (hj : j ∈ V) (f : Edge → ℕ) :
    ∑ A ∈ V.powerset, f (exchange i j A) = ∑ A ∈ V.powerset, f A := by
  have he {A} (ha : A ∈ V.powerset) :=
    mem_powerset.mpr (exchange_sub hi hj (mem_powerset.mp ha))
  exact sum_bij' (fun A _ => exchange i j A) (fun A _ => exchange i j A)
    (fun _ ha => he ha) (fun _ ha => he ha) (fun _ _ => exchange_twice ..)
    (fun _ _ => exchange_twice ..) (fun _ _ => rfl)

theorem totalHit_preserved (hi : i ∈ V) (hj : j ∈ V) {h : ℕ} (h₁ : h ≠ i) (h₂ : h ≠ j)
    (P : Edge → Prop) : totalHit V h (prefer i j P) = totalHit V h P := by
  have hh (A : Edge) : hit h (prefer i j P) A + hit h (prefer i j P) (exchange i j A) =
      hit h P A + hit h P (exchange i j A) := by
    have he : h ∈ exchange i j A ↔ h ∈ A := by simp [exchange,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    unfold hit
    simp only [he]
    split
    · have hb := prefer_sum i j P A
      have hcast (R : Prop) : (bonus R:ℝ) = flag R := by by_cases hr : R <;> simp [bonus,flag,hr]
      apply Nat.cast_injective (R := ℝ)
      simpa only [Nat.cast_add,hcast] using hb
    rfl
  have hsum := sum_congr (s₁ := V.powerset) rfl (fun A _ => hh A)
  rw [sum_add_distrib,sum_add_distrib,hit_exchange hi hj (hit h (prefer i j P)),
    hit_exchange hi hj (hit h P)] at hsum
  unfold totalHit; omega

theorem hit_increases (P : Edge → Prop) (A : Edge) (i j : ℕ) :
    hit i P A ≤ hit i (prefer i j P) A := by
  by_cases hi : i ∈ A
  · by_cases h : P A
    · have hn : prefer i j P A := by simp [prefer,hi,h]
      simp [hit,hi,bonus_of hn,bonus_of h]
    simp [hit,hi,bonus_not h]
  simp [hit,hi]

theorem totalHit_strict (hi : i ∈ V) (_hj : j ∈ V) (hne : i ≠ j)
    (hf : ¬ Priority V P i j) : totalHit V i P < totalHit V i (prefer i j P) := by
  unfold Priority at hf
  push Not at hf
  obtain ⟨A,ha,hi',hj',hp,hp'⟩ := hf
  apply sum_lt_sum (fun A _ => hit_increases P A i j)
  refine ⟨insert i A,mem_powerset.mpr (insert_subset hi ha),?_⟩
  have he : exchange i j (insert i A) = insert j A := by
    rw [exchange_side (mem_insert_self ..) (by simp [hne.symm,hj']),erase_insert hi']
  have hn : prefer i j P (insert i A) := by simp [prefer,he,hp]
  simp [hit,bonus_of hn,bonus_not hp']

theorem potential_gain (hH : H ⊆ V) (hi : i ∈ H) (hj : j ∈ V) (hj' : j ∉ H)
    (hf : ¬ Priority V T.B i j ∨ ¬ Priority V T.K i j) :
    potential V H T < potential V H (T.prefer i j) := by
  have hi' := hH hi
  have hne := ne_of_mem_of_not_mem hi hj'
  have h₁ (P) : totalHit V i P ≤ totalHit V i (prefer i j P) :=
    sum_le_sum fun A _ => hit_increases P A i j
  apply sum_lt_sum
  · intro k hk
    by_cases he : k = i
    · subst k; exact add_le_add (h₁ _) (h₁ _)
    simp only [Table.prefer,totalHit_preserved hi' hj he (ne_of_mem_of_not_mem hk hj'),le_refl]
  refine ⟨i,hi,?_⟩
  rcases hf with hf | hf
  · exact Nat.add_lt_add_of_lt_of_le (totalHit_strict hi' hj hne hf) (h₁ _)
  · exact Nat.add_lt_add_of_le_of_lt (h₁ _) (totalHit_strict hi' hj hne hf)

end
end FixT
