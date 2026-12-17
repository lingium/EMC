module

public import FixT.GateHead

/-! The two alternatives now supply the same head and merge inputs. -/

@[expose] public section
open Filter LargeKT

namespace FixT
noncomputable section
variable {s : ℕ}

structure Witness (s : ℕ) extends Chain s where
  heads : toChain.Heads
  merged : toChain.Merged

theorem witness (hs : 3 ≤ s) (hu : Upper s) (hf : ¬(Upper (s+1) ∧ Stable (s+1))) :
    Nonempty (Witness s) := by
  by_cases h : Upper (s+1)
  · obtain ⟨V,H,T,α,hp,hv,hm,hl,ha⟩ := star_sequence hs h (fun he => hf ⟨h,he⟩)
    have he := (hv.const_sub (x (s+1))).div_const (1-x (s+1))
    rw [sub_self,zero_div] at he
    let b : Chain s :=
      ⟨V,T,0,_,fun n => (hp n).toStandard,hv,hm,zero_lt_one,
        fun n => deletion_bound hs h (hp n).toStandard,he⟩
    obtain ⟨hH⟩ := Chain.protected_heads (b := b) hs h hp hl ha
    exact ⟨⟨b,hH,fun _ _ hδ hε => b.merge_of_upper hs hu h hδ _ hε⟩⟩
  obtain ⟨e,J,hJ⟩ := choose_top hs h
  obtain ⟨a,ha,ha',hv,hm⟩ := e.limits hs h
  let b : Chain s := ⟨e.V,e.T,a,_,e.standard,hv,hm,ha',e.delete_control hs h,e.delete_zero hs h hv⟩
  obtain ⟨hH⟩ := gated_heads (b := b) hs h e hJ rfl rfl ha
  have hsel : b.Selected := .inl ⟨h,ha,e,rfl,rfl⟩
  exact ⟨⟨b,hH,hsel.merged hs hu⟩⟩

theorem Witness.mergeSmall (a : Witness s) : a.toChain.MergeSmall :=
  fun ε hε => a.merged _ ε (by norm_num : (0:ℝ) < 1/2) hε

end
end FixT
