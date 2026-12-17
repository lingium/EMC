module

public import FixT.Gradient
public import FixT.Ratio

/-! The two kinds of downward jumps and the exact cost of deleting a coordinate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {V A : Edge} {T : Table} {i s t : ℕ}

namespace Table
def dropHigh (T : Table) (i : ℕ) (A : Edge) := T.K A ∧ ¬T.K (insert i A)
def dropLow (T : Table) (i : ℕ) (A : Edge) := T.B A ∧ ¬T.B (insert i A)
def middleRow (T : Table) (A : Edge) := T.B A ∧ ¬T.K A
def beta (T : Table) (t : ℕ) (V : Edge) (i : ℕ) := q t * prob t (V.erase i) (T.dropHigh i)
def eta (T : Table) (t : ℕ) (V : Edge) (i : ℕ) := q t * prob t (V.erase i) (T.dropLow i)
def loss (T : Table) (c : ℝ) (i : ℕ) (A : Edge) :=
  flag (T.dropHigh i A) + c * flag (T.dropLow i A)

theorem middle_prob (t : ℕ) (hn : Below V T.K T.B) :
    prob t V T.middleRow = prob t V T.B - prob t V T.K := by
  unfold prob
  rw [← bern_sub]
  apply bern_congr
  intro A ha
  by_cases hk : T.K A
  · simp [middleRow,flag,hk,hn A ha hk]
  by_cases hb : T.B A <;> simp [middleRow,flag,hk,hb]

theorem Down.tilt_diff (h : T.Down V i) (ha : A ⊆ V) (c : ℝ) :
    diff i (T.tilt c) A = -T.loss c i A := by
  obtain ⟨hB,hK⟩ := h A ha
  have hl : flag (T.zero (insert i A)) = flag (T.zero A) + flag (T.dropLow i A) := by
    by_cases hb : T.B (insert i A)
    · simp [Table.zero,dropLow,flag,hb,hB hb]
    · by_cases hh : T.B A <;> simp [Table.zero,dropLow,flag,hb,hh]
  have hk : flag (T.K A) = flag (T.K (insert i A)) + flag (T.dropHigh i A) := by
    by_cases ha' : T.K (insert i A)
    · simp [dropHigh,flag,ha',hK ha']
    · by_cases hk' : T.K A <;> simp [dropHigh,flag,ha',hk']
  unfold diff tilt loss
  rw [hl,hk]
  ring

theorem Down.weight (h : T.Down V i) (ht : 3 ≤ t) (c : ℝ) :
    slope (p t) V (T.tilt c) i = -(T.beta t V i + c*T.eta t V i) := by
  unfold Cube.slope
  rw [show 1-p t = q t by linarith [(probs ht).2.2]]
  have he : bern (p t) (V.erase i) (diff i (T.tilt c)) =
      -1 * bern (p t) (V.erase i) (T.loss c i) := by
    rw [← bern_mul]
    exact bern_congr fun _ ha => by simp [h.tilt_diff (ha.trans (erase_subset ..))]
  rw [he,beta,eta]
  unfold loss prob
  rw [bern_add,bern_mul]
  ring

theorem cost_middle (hs : 3 ≤ s) (hi : i ∈ V)
    (he : T.Extends V) :
    T.eta (s+1) V i + p s*T.beta (s+1) V i ≤ prob (s+1) V T.middleRow := by
  obtain ⟨hp,hp',hg,_⟩ := conditional_bias hs
  have hq : q (s+1) = 1-p (s+1) := by linarith [(probs (show 3 ≤ s+1 by omega)).2.2]
  rw [beta,eta,hq,← mul_assoc,hg]
  unfold prob
  conv_rhs => rw [← insert_erase hi,bern_insert (notMem_erase i V)]
  rw [← bern_mul,← bern_mul,← bern_add]
  apply bern_le hp.le hp'.le
  intro A ha
  have ha' := ha.trans (erase_subset ..)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp'.le)
    by_cases hd : T.dropLow i A
    · rw [flag_of _ hd,flag_of _ (show T.middleRow A from ⟨hd.1,mt (he A ha' i hi) hd.2⟩)]
    · rw [flag_not _ hd]; exact flag_nonneg _
  · apply mul_le_mul_of_nonneg_left _ hp.le
    by_cases hd : T.dropHigh i A
    · rw [flag_of _ hd,flag_of _ (show T.middleRow (insert i A) from ⟨he A ha' i hi hd.1,hd.2⟩)]
    · rw [flag_not _ hd]; exact flag_nonneg _

theorem Down.delete_gain (h : T.Down V i) (hs : 3 ≤ s) (hi : i ∈ V) (c : ℝ) :
    bern (p (s+1)) (V.erase i) ((T.delete i).tilt c) - bern (p (s+1)) V (T.tilt c) =
      c * p s * T.eta (s+1) V i - T.beta (s+1) V i := by
  have hg := (conditional_bias hs).2.2.1
  have hq : q (s+1) = 1-p (s+1) := by linarith [(probs (show 3 ≤ s+1 by omega)).2.2]
  rw [beta,eta,hq,← mul_assoc _ (1-p (s+1)), mul_assoc c (p s),hg]
  conv_lhs => rhs; rw [← insert_erase hi,bern_insert (notMem_erase i V)]
  unfold prob
  rw [← bern_sub, ← bern_mul, ← bern_mul, ← bern_sub]
  apply bern_congr
  intro A ha
  have ha' := ha.trans (erase_subset ..)
  have hh := h.tilt_diff ha' c
  have hk : flag (T.K A) = flag (T.K (insert i A)) + flag (T.dropHigh i A) := by
    by_cases h1 : T.K (insert i A)
    · simp [dropHigh,flag,h1,(h A ha').2 h1]
    · by_cases hk' : T.K A <;> simp [dropHigh,flag,h1,hk']
  change flag (T.K (insert i A)) - c*flag (T.zero A) - _ = _
  unfold diff loss tilt at hh
  unfold tilt
  linarith only [hk,congrArg (p (s+1) * ·) hh]

end Table
end
end FixT
