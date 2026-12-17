module

public import FixT.VarianceLimit
public import FixT.CapBound

/-! The section means are exact finite-dimensional equalities. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

variable {s i : ℕ} {T : Table} {V A : Edge}

theorem bias_inverse (hs : 3 ≤ s) : (1+p s)*q (s+1) = 1 := by
  rw [add_mul,one_mul,p_relation hs]; linarith [(probs (show 3 ≤ s+1 by omega)).2.2]

theorem p_mul (hs : 3 ≤ s) : (1+p s)*p (s+1) = p s := by
  linarith [(conditional_bias hs).2.2.1]

namespace Table

theorem Down.split_K (hd : T.Down V i) (ha : A ⊆ V.erase i) :
    flag (T.K A) = T.keep i A + T.falls i A := by
  have h₁ := (hd A (ha.trans (erase_subset ..))).2
  by_cases hk : T.K (insert i A)
  · simp [keep,falls,dropHigh,flag,hk,h₁ hk]
  by_cases hb : T.K A <;> simp [keep,falls,dropHigh,flag,hk,hb]

theorem Down.split_M (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Down V i) (ha : A ⊆ V.erase i) :
    T.mid A = T.sameMid i A + T.dies i A ∧
    T.mid (insert i A) = T.sameMid i A + T.falls i A := by
  have ha' := ha.trans (erase_subset ..)
  have h₁ := ht.nested _ ha'
  have h₂ := ht.nested _ (insert_subset hi ha')
  have h₃ := ht.extend _ ha' i hi
  obtain ⟨h₄,h₅⟩ := hd A ha'
  by_cases h : T.K (insert i A)
  · simp [mid,sameMid,dies,falls,middleRow,dropLow,dropHigh,flag,h,h₅ h,h₂ h,h₁ (h₅ h)]
  by_cases hk : T.K A
  · simp [mid,sameMid,dies,falls,middleRow,dropLow,dropHigh,flag,h,hk,h₃ hk,h₁ hk]
  by_cases hb : T.B (insert i A)
  · simp [mid,sameMid,dies,falls,middleRow,dropLow,dropHigh,flag,h,hk,hb,h₄ hb]
  by_cases hh : T.B A <;> simp [mid,sameMid,dies,falls,middleRow,dropLow,dropHigh,flag,h,hk,hb,hh]

theorem falls_mean (hs : 3 ≤ s) (T : Table) (V : Edge) (i : ℕ) :
    bern (p (s+1)) (V.erase i) (T.falls i) = (1+p s)*T.beta (s+1) V i := by
  rw [beta,← mul_assoc,bias_inverse hs,one_mul]; rfl

theorem dies_mean (hs : 3 ≤ s) (T : Table) (V : Edge) (i : ℕ) :
    bern (p (s+1)) (V.erase i) (T.dies i) = (1+p s)*T.eta (s+1) V i := by
  rw [eta,← mul_assoc,bias_inverse hs,one_mul]; rfl

theorem Down.keep_mean (hs : 3 ≤ s) (hi : i ∈ V) (hd : T.Down V i) :
    bern (p (s+1)) (V.erase i) (T.keep i) = prob (s+1) V T.K - T.beta (s+1) V i := by
  have hq : q (s+1) = 1-p (s+1) := by linarith [(probs (show 3 ≤ s+1 by omega)).2.2]
  have he := bern_congr (p := p (s+1)) (U := V.erase i) (fun A ha => hd.split_K ha)
  rw [bern_add] at he
  unfold prob
  conv_rhs => lhs; rw [← insert_erase hi,bern_insert (notMem_erase i V),bern_add,bern_mul,bern_mul,he]
  rw [beta,hq]
  unfold keep falls prob at *
  ring

theorem Down.same_mean (hs : 3 ≤ s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    bern (p (s+1)) (V.erase i) (T.sameMid i) =
      prob (s+1) V T.middleRow - T.eta (s+1) V i - p s*T.beta (s+1) V i := by
  have hq : q (s+1) = 1-p (s+1) := by linarith [(probs (show 3 ≤ s+1 by omega)).2.2]
  have hh : prob (s+1) V T.middleRow = bern (p (s+1)) V T.mid := rfl
  rw [hh]
  conv_rhs => lhs; lhs; rw [← insert_erase hi,bern_insert (notMem_erase i V)]
  have h₀ := bern_congr (p := p (s+1)) (U := V.erase i) (fun A ha => (hd.split_M ht hi ha).1)
  have h₁ := bern_congr (p := p (s+1)) (U := V.erase i) (fun A ha => (hd.split_M ht hi ha).2)
  rw [bern_add] at h₀ h₁
  rw [bern_add,bern_mul,bern_mul,h₀,h₁,beta,eta,← mul_assoc,p_relation hs,hq]
  unfold prob dies falls
  ring

theorem Down.zero_mean (hs : 3 ≤ s) (hi : i ∈ V) (hd : T.Down V i) :
    prob (s+1) (V.erase i) T.zero = prob (s+1) V T.zero - p s*T.eta (s+1) V i := by
  have he : bern (p (s+1)) (V.erase i) (fun X => flag (T.zero (insert i X))) =
      prob (s+1) (V.erase i) T.zero + prob (s+1) (V.erase i) (T.dropLow i) := by
    unfold prob
    rw [← bern_add]
    apply bern_congr
    intro A ha
    have hh := (hd _ (ha.trans (erase_subset ..))).1
    by_cases hb : T.B (insert i A)
    · simp [Table.zero,dropLow,hb,hh hb,flag]
    by_cases hk : T.B A <;> simp [Table.zero,dropLow,hb,hk,flag]
  unfold prob
  conv_rhs => lhs; rw [← insert_erase hi,bern_insert (notMem_erase i V),bern_add,bern_mul,bern_mul,he]
  rw [eta,← mul_assoc,p_relation hs]
  unfold prob
  ring

end Table
end
end FixT
