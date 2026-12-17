module

public import FixT.GateControl

/-! Uniform estimates on deletion, independent of the number of coordinates. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {V : Edge} {T : Table} {i s : ℕ}

theorem both_directions (hu : T.Up V i) (t : ℕ) :
    T.beta t V i = 0 ∧ T.eta t V i = 0 := by
  have h₀ (P : Edge → Prop) (h : ∀ A ⊆ V, P A → P (insert i A)) :
      q t * prob t (V.erase i) (fun A => P A ∧ ¬P (insert i A)) = 0 := by
    have hh : prob t (V.erase i) (fun A => P A ∧ ¬P (insert i A)) = 0 := by
      refine (bern_congr ?_).trans (bern_const ..)
      intro A ha
      exact flag_not _ fun hh => hh.2 (h A (ha.trans (erase_subset ..)) hh.1)
    rw [hh,mul_zero]
  exact ⟨h₀ T.K (fun A ha => (hu A ha).2),h₀ T.B (fun A ha => (hu A ha).1)⟩

def DeleteControl (s : ℕ) (V : Edge) (T : Table) (ε : ℝ) : Prop :=
  ∀ i ∈ V, T.Down V i →
    odds (s+1)*p s*T.eta (s+1) V i - T.beta (s+1) V i ≤ ε

theorem deletion_bound (hs : 3 ≤ s) (hu : Upper (s+1)) (h : Standard (s+1) V T) :
    DeleteControl s V T ((x (s+1)-T.value (s+1) V)/(1-x (s+1))) := by
  intro i hi hd
  have hx : 0 < 1-x (s+1) := by
    obtain ⟨hp,hq,hpq⟩ := probs (by omega : 3 ≤ s+1)
    linarith [(phase_bounds (show 3 ≤ s+1 by omega)).2]
  have hh := hu _ _ (delete_legal h.legal h.nested hi hd) (Table.delete_nested h.nested hi hd)
  rw [hd.delete_value hs hi] at hh
  rw [le_div_iff₀ hx]
  linarith only [hh]

namespace Extremal
variable (e : Extremal (s+1))

def deleteError (s : ℕ) (a : Extremal (s+1)) (n : ℕ) :=
  (x (s+1)+a.slack n - (a.T n).value (s+1) (a.V n))/(1-x (s+1))

theorem delete_control (hs : 3 ≤ s) (h : ¬Upper (s+1)) (n : ℕ) :
    DeleteControl s (e.V n) (e.T n) (deleteError s e n) := by
  have ht : 3 ≤ s+1 := by omega
  have hx : 0 < 1-x (s+1) := by linarith [(phase_bounds ht).2,(probs ht).1,(probs ht).2.2]
  have htop : (e.T n).value (s+1) (e.V n) ≤ x (s+1)+e.slack n :=
    e.compare ht h n (e.disjoint n) (e.opt n).legal (e.opt n).nested
  intro i hi hd
  unfold deleteError
  rw [le_div_iff₀ hx]
  by_cases hu : (e.T n).Up (e.V n) i
  · obtain ⟨hb,he⟩ := both_directions hu (s+1)
    rw [hb,he,mul_zero,sub_zero,zero_mul]
    exact sub_nonneg.mpr htop
  have hiv : i ∈ e.ground n := (mem_union.mp hi).resolve_right fun hi' =>
    hu (gate_fresh (e.disjoint n) hi' (e.trigger n).1)
  have hd' := ((e.opt n).unate i hiv).resolve_left
    (fun hup => hu (gate_up (e.disjoint n) hiv hup))
  have hh := e.compare ht h n ((e.disjoint n).mono_left (erase_subset i _))
    (delete_legal (e.opt n).legal (e.opt n).nested hiv hd')
    (Table.delete_nested (e.opt n).nested hiv hd')
  rw [← gate_delete (e.disjoint n) hiv] at hh
  change ((e.T n).delete i).value (s+1) ((e.V n).erase i) ≤ _ at hh
  rw [hd.delete_value hs hi] at hh
  linarith only [hh]

theorem delete_zero (hs : 3 ≤ s) (h : ¬Upper (s+1))
    (hv : Converges (fun n => (e.T n).value (s+1) (e.V n)) (x (s+1))) :
    Converges (deleteError s e) 0 := by
  have hh := (((e.slack_zero (by omega) h).const_add (x (s+1))).sub hv).div_const (1-x (s+1))
  rw [add_zero,sub_self,zero_div] at hh
  exact hh

end Extremal
end
end FixT
