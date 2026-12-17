module

public import FixT.Jump

/-! The sign of each coordinate's contribution to the third mixed moment. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

variable {T : Table} {s i : ℕ} {V : Edge}

def Table.directional (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  pair (p (s+1)) (V.erase i) (diff i (T.J s)) (fun A => T.Z s V (insert i A))

theorem flag_mono {P Q : Prop} (hp : P → Q) : flag P ≤ flag Q := by
  by_cases h : P
  · rw [flag_of _ h,flag_of _ (hp h)]
  · rw [flag_not _ h]; exact flag_nonneg _

theorem odds_pos (hs : 3 ≤ s) : 0 < odds s := zero_lt_one.trans (odds_gt_one hs)

theorem Table.Up.signed (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hi : i ∈ V) (hup : T.Up V i) :
    0 ≤ Cube.slope (p (s+1)) V (T.J s) i ∧ 0 ≤ T.directional s V i := by
  obtain ⟨hp,hp',_⟩ := conditional_bias hs
  have hd (A : Edge) (ha : A ⊆ V.erase i) : 0 ≤ diff i (T.J s) A := by
    obtain ⟨hb,hk⟩ := hup A (ha.trans (erase_subset ..))
    exact sub_nonneg.mpr (sub_le_sub (flag_mono hk)
      (mul_le_mul_of_nonneg_left (flag_mono (mt hb)) (odds_pos hs).le))
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hp'.le) ((bern_const (p (s+1)) _ 0).ge.trans
      (bern_le hp.le hp'.le hd))
  rw [Table.directional,pair,← bern_const (p (s+1)) (V.erase i) 0]
  apply bern_le hp.le hp'.le
  intro A ha
  have ha' := ha.trans (erase_subset ..)
  have hi' := insert_subset hi ha'
  by_cases hb : T.B (insert i A)
  · exact mul_nonneg (hd _ ha) (z_nonneg hs hu h.legal h.nested hi' hb)
  have hb' := mt (hup _ ha').1 hb
  have hk := mt (h.nested _ hi') hb
  have hk' := mt (h.nested _ ha') hb'
  simp [diff,Table.J,Table.zero,flag,hb,hb',hk,hk']

theorem Table.Down.Z_diff (hs : 3 ≤ s) (hi : i ∈ V) (hd : T.Down V i)
    {A : Edge} (ha : A ⊆ V.erase i) :
    T.Z s V (insert i A) = T.Z s V A -
      disjointAvg (p s) (V.erase i) (T.loss (odds s) i) A := by
  have hh := response_diff (probs hs).1 (notMem_erase i V) ha (T.J s)
  rw [insert_erase hi] at hh
  have he : disjointAvg (p s) (V.erase i) (diff i (T.J s)) A =
      -disjointAvg (p s) (V.erase i) (T.loss (odds s) i) A := by
    unfold disjointAvg
    rw [← neg_one_mul,← bern_mul]
    refine bern_congr fun B hb => ?_
    rw [neg_one_mul]
    exact hd.tilt_diff (hb.trans ((sdiff_subset ..).trans (erase_subset ..))) _
  rw [he,diff] at hh
  change response _ _ _ _ = response _ _ _ _ - _
  exact sub_eq_iff_eq_add'.mp hh |> fun h => by simpa only [sub_eq_add_neg] using h

theorem Table.Down.signed (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    -odds s * pair (p (s+1)) (V.erase i) (fun A => flag (T.dropLow i A))
        (disjointAvg (p s) (V.erase i) (T.loss (odds s) i)) ≤
      -T.directional s V i := by
  obtain ⟨hp,hp',_⟩ := conditional_bias hs
  have hc := odds_pos hs
  rw [Table.directional,pair,pair,← bern_mul,← neg_one_mul (bern _ _ _),← bern_mul]
  apply bern_le hp.le hp'.le
  intro A ha
  have ha' := ha.trans (erase_subset ..)
  have hi' := insert_subset hi ha'
  have he : diff i (T.J s) A = -T.loss (odds s) i A := hd.tilt_diff ha' _
  have hE : 0 ≤ flag (T.dropHigh i A) * T.Z s V (insert i A) := by
    by_cases hb : T.dropHigh i A
    · exact mul_nonneg (flag_nonneg _) (z_nonneg hs hu h.legal h.nested hi' (h.extend _ ha' i hi hb.1))
    · rw [flag_not _ hb,zero_mul]
  have hH : 0 ≤ odds s * flag (T.dropLow i A) * T.Z s V A := by
    by_cases hb : T.dropLow i A
    · exact mul_nonneg (mul_nonneg hc.le (flag_nonneg _)) (z_nonneg hs hu h.legal h.nested ha' hb.1)
    · rw [flag_not _ hb,mul_zero,zero_mul]
  rw [he,Table.loss]
  have hz := hd.Z_diff hs hi ha
  linarith only [hE,hH,congrArg (fun y => odds s * flag (T.dropLow i A) * y) hz]

end
end FixT
