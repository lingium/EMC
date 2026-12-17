module

public import FixT.Limits
public import FixT.Negative

/-! Independent thinning of the high level. The auxiliary bits do not
change the positive level, even after conditioning on an original coordinate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {P : Edge → Prop} {V U : Edge} {T : Table} {t : ℕ}

def Table.gate (T : Table) (V U : Edge) (P : Edge → Prop) : Table :=
  ⟨fun A => T.B (A ∩ V), fun A => T.K (A ∩ V) ∧ P (A ∩ U)⟩

theorem Table.Legal.gate (h : T.Legal V t) (hd : Disjoint V U) (P : Edge → Prop) :
    (T.gate V U P).Legal (V ∪ U) t := by
  intro A ha hp hb I hi
  have he (i) : #(A i) = #(A i ∩ V) + #(A i ∩ U) := by
    rw [← card_union_of_disjoint (hd.mono (show A i ∩ V ⊆ V from inter_subset_right ..)
      (show A i ∩ U ⊆ U from inter_subset_right ..)),← inter_union_distrib_left,inter_eq_left.mpr (ha i)]
  have hv := h (fun i => A i ∩ V) (fun _ => inter_subset_right ..)
    (fun _ _ hne => (hp hne).mono (inter_subset_left ..) (inter_subset_left ..))
    hb I (fun i hij => (hi i hij).1)
  have hu := disjoint_total (E := U) (f := fun i => A i ∩ U)
    (fun _ _ hne => (hp hne).mono (inter_subset_left ..) (inter_subset_left ..))
    (fun _ => inter_subset_right ..)
  simp_rw [he]
  rw [sum_add_distrib,card_union_of_disjoint hd,add_right_comm]
  exact Nat.add_le_add hv hu

theorem gate_original {i : ℕ} (hd : Disjoint V U) (hi : i ∈ V) :
    ((T.gate V U P).Up (V ∪ U) i ↔ ∀ A ⊆ V ∪ U,
      (T.B (A ∩ V) → T.B (insert i (A ∩ V))) ∧
      (T.K (A ∩ V) ∧ P (A ∩ U) → T.K (insert i (A ∩ V)) ∧ P (A ∩ U))) ∧
    (T.Down V i → (T.gate V U P).Down (V ∪ U) i) := by
  have hni := disjoint_left.mp hd hi
  constructor
  · simp only [Table.Up,Table.gate,insert_inter_of_mem hi,insert_inter_of_notMem hni]
  intro h A _
  obtain ⟨h₁,h₂⟩ := h _ (show A ∩ V ⊆ V from inter_subset_right ..)
  simp only [Table.gate,insert_inter_of_mem hi,insert_inter_of_notMem hni]
  exact ⟨h₁,fun hh => ⟨h₂ hh.1,hh.2⟩⟩

theorem gate_up {i : ℕ} (hd : Disjoint V U) (hi : i ∈ V) (h : T.Up V i) :
    (T.gate V U P).Up (V ∪ U) i := by
  rw [(gate_original hd hi).1]
  intro A _
  obtain ⟨h₁,h₂⟩ := h _ (show A ∩ V ⊆ V from inter_subset_right ..)
  exact ⟨h₁,fun hh => ⟨h₂ hh.1,hh.2⟩⟩

theorem gate_fresh {i : ℕ} (hd : Disjoint V U) (hi : i ∈ U) (hm : IncreasingOn U U P) :
    (T.gate V U P).Up (V ∪ U) i := by
  intro A _
  simp only [Table.gate,insert_inter_of_mem hi,insert_inter_of_notMem (disjoint_right.mp hd hi)]
  exact ⟨id,fun h => ⟨h.1,hm _ (inter_subset_right ..) i hi h.2⟩⟩

theorem Standard.gate (h : Standard t V T) (hd : Disjoint V U) (hm : IncreasingOn U U P) :
    Standard t (V ∪ U) (T.gate V U P) := by
  refine ⟨h.legal.gate hd P,fun A _ he => h.nested _ (show A ∩ V ⊆ V from inter_subset_right ..) he.1,?_,?_⟩
  · intro A _ i hi hk
    by_cases hiv : i ∈ V
    · change T.B (insert i A ∩ V)
      rw [insert_inter_of_mem hiv]
      exact h.extend _ (show A ∩ V ⊆ V from inter_subset_right ..) i hiv hk.1
    · change T.B (insert i A ∩ V)
      rw [insert_inter_of_notMem hiv]
      exact h.nested _ (show A ∩ V ⊆ V from inter_subset_right ..) hk.1
  intro i hi
  rcases mem_union.mp hi with hiv | hiu
  · exact (h.unate i hiv).imp (gate_up hd hiv) (gate_original hd hiv).2
  · exact .inl (gate_fresh hd hiu hm)

theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [flag,p,q]

theorem gate_prob (hd : Disjoint V U) (T : Table) (P : Edge → Prop) (t : ℕ) :
    prob t (V ∪ U) (T.gate V U P).K = prob t V T.K * prob t U P ∧
    prob t (V ∪ U) (T.gate V U P).B = prob t V T.B ∧
    prob t (V ∪ U) (T.gate V U P).zero = prob t V T.zero := by
  rw [Table.zero_mass,Table.zero_mass]
  simp only [Table.gate,prob,flag_and]
  rw [bern_union_product hd _ (fun A => flag (T.K A)) (fun A => flag (P A)),
    bern_marginal (subset_union_left (s₁ := V) (s₂ := U)) _ (fun A => flag (T.B A))]
  exact ⟨rfl,rfl,rfl⟩

theorem gate_value (hd : Disjoint V U) (T : Table) (P : Edge → Prop) (t : ℕ) :
    (T.gate V U P).value t (V ∪ U) = x t +
      ((1-x t)*prob t U P*prob t V T.K - x t*prob t V T.zero) := by
  obtain ⟨hk,hb,_⟩ := gate_prob hd T P t
  rw [Table.value,hk,hb,Table.zero_mass]; ring

end
end FixT
