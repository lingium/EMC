module

public import FixT.ThreePairs

/-! Sections, first coefficients, and the two protected coordinates. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

def linkB (V : Edge) (T : Table) (i : ℕ) :=
  bern (p 3) (V.erase i) fun A => indB T (insert i A)

variable {V H : Edge} {T : Table} {r : ℝ} {i j : ℕ}

theorem link_coeff (hi : i ∈ V) (T : Table) :
    2*skew*linB V T i = linkB V T i - massB V T := by
  rw [linB,cb,Cube.singleton bias_pos bias_lt hi]
  have he : massB V T =
      (1-p 3) * bern (p 3) (V.erase i) (indB T) + p 3 * linkB V T i := by
    unfold massB
    conv_lhs => rw [← insert_erase hi,bern_insert (notMem_erase _ _),bern_add,bern_mul,bern_mul]
    rfl
  have hsk : 2*skew*sd (p 3) = 1 - p 3 := by
    unfold skew
    linarith only [sd_sq bias_pos bias_lt, show p 3 = 1/3 by norm_num [p],
      show (p 3)^2 = 1/9 by norm_num [p]]
  rw [he,← mul_assoc,hsk]
  unfold diff linkB
  rw [bern_sub]
  ring

theorem linked_square (V : Edge) (T : Table) (i : ℕ) :
    (2*skew*linB V T i)^2 = 2*linB V T i^2 := by
  rw [mul_pow,mul_pow,skew_sq]
  ring

theorem link_lower (h : Standard 3 V T) (hi : i ∈ V) :
    prob 3 V T.K ≤ linkB V T i := by
  unfold prob linkB
  conv_lhs => rw [← insert_erase hi, bern_insert (notMem_erase _ _)]
  apply bern_le bias_pos.le bias_lt.le
  intro A ha
  have ha' := ha.trans (erase_subset ..)
  by_cases hB : T.B (insert i A)
  · rw [indB,flag_of _ hB]
    have h₁ := mul_le_mul_of_nonneg_left (flag_le_one (T.K A)) (sub_nonneg.mpr bias_lt.le)
    have h₂ := mul_le_mul_of_nonneg_left (flag_le_one (T.K (insert i A))) bias_pos.le
    linarith only [h₁,h₂]
  · have hk := mt (h.extend A ha' i hi) hB
    have hk' := mt (h.nested _ (insert_subset hi ha')) hB
    simp [indB,flag_not _ hk,flag_not _ hk',flag_not _ hB]

theorem link_upper (V : Edge) (T : Table) (i : ℕ) : linkB V T i ≤ 1 :=
  (bern_le bias_pos.le bias_lt.le (fun A _ => flag_le_one (T.B (insert i A)))).trans_eq
    (bern_one ..)

theorem priority_link (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j)
    (h : Priority V T.B i j) : linkB V T j ≤ linkB V T i := by
  unfold linkB
  have hi' : i ∈ V.erase j := mem_erase.mpr ⟨hne,hi⟩
  have hj' : j ∈ V.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  conv_lhs => rw [← insert_erase hi',bern_insert (notMem_erase _ _)]
  conv_rhs => rw [← insert_erase hj',bern_insert (notMem_erase _ _),erase_right_comm]
  apply bern_le bias_pos.le bias_lt.le
  intro A ha
  have hai := notMem_mono ha (notMem_erase _ _)
  have haj := notMem_mono (ha.trans (erase_subset ..)) (notMem_erase _ _)
  have hh : indB T (insert j A) ≤ indB T (insert i A) := by
    by_cases hjA : T.B (insert j A)
    · have hiA := h A ((ha.trans (erase_subset ..)).trans (erase_subset ..)) hai haj hjA
      simp [indB,flag_of _ hiA,flag_of _ hjA]
    · rw [indB,flag_not _ hjA]
      exact flag_nonneg _
  rw [insert_comm j i]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr bias_lt.le)) le_rfl

theorem Near.coord (h : Near r V T) (hi : i ∈ V) :
    -r ≤ 2*skew*linB V T i ∧ 2*skew*linB V T i ≤ 4/9+r := by
  rw [link_coeff hi]
  have hm : massB V T - prob 3 V T.K ≤ r^2/1000000 := h.middle
  exact ⟨by linarith only [hm,h.tiny,h.pos,link_lower h.toStandard hi],
    by linarith only [link_upper V T i,(abs_le.mp h.mass_bounds.1).1]⟩

theorem Near.coord_sq (h : Near r V T) (hi : i ∈ V) :
    linB V T i^2 ≤ 8/81+r := by
  obtain ⟨hl,hu⟩ := h.coord hi
  have h' : |2*skew*linB V T i| ≤ 4/9 + r := abs_le.mpr ⟨by linarith,hu⟩
  have hsq := sq_le_sq.mpr (h'.trans (le_abs_self _))
  rw [linked_square] at hsq
  linarith only [hsq,h.tiny,h.pos]

theorem missing_link (hi : i ∈ V) (T : Table) :
    prob 3 V (fun A => i ∈ A ∧ ¬ T.B A) = (1-linkB V T i)/3 := by
  unfold prob linkB
  conv_lhs => rw [← insert_erase hi,bern_insert (notMem_erase _ _)]
  rw [show (1 - bern (p 3) (V.erase i) (fun A => indB T (insert i A)))/3 =
      bern (p 3) (V.erase i) (fun A => (1/3)*(1-indB T (insert i A))) by
    rw [bern_mul,bern_sub,bern_one];ring]
  apply bern_congr
  intro A ha
  have hai := notMem_mono ha (notMem_erase _ _)
  by_cases hb : T.B (insert i A) <;> simp [flag,hb,indB,hai,p]

theorem disjoint_prob (hs : H ⊆ V) (hc : #H = 2) :
    prob 3 V (fun A => Disjoint A H) = 4/9 := by
  have he (A : Edge) : Disjoint A H ↔ #(A ∩ H) = 0 := disjoint_iff_inter_eq_empty.trans card_eq_zero.symm
  simp only [prob,he]
  rw [bern_marginal hs (p 3) (fun A => flag (#A = 0)),bern_count,binWeight,hc]
  norm_num [p,Nat.choose]

theorem away_bound (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j) (T : Table) :
    prob 3 V (fun A => T.B A ∧ Disjoint A ({i,j}:Edge)) ≤
      massB V T - 5/9 + (1-linkB V T i)/3 + (1-linkB V T j)/3 := by
  let H : Edge := {i,j}
  have h₁ : H ⊆ V := insert_subset hi (singleton_subset_iff.mpr hj)
  have h₂ : #H = 2 := by simp [H,hne]
  have hd := disjoint_prob h₁ h₂
  rw [← missing_link hi,← missing_link hj,show (5:ℝ)/9 = 1-prob 3 V (fun A => Disjoint A H)
    by linarith only [hd]]
  unfold massB prob
  rw [← bern_one (p 3) V, ← bern_sub, ← bern_sub, ← bern_add, ← bern_add]
  apply bern_le bias_pos.le bias_lt.le
  intro A _
  by_cases hB : T.B A <;> by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A <;>
    norm_num [indB,flag,H,hB,hiA,hjA,disjoint_insert_right,disjoint_singleton_right]

end
end FixT.Three
