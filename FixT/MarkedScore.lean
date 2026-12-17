module

public import FixT.Marked

/-! Lower bound on the score from the two sections of a decreasing coordinate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Table
noncomputable section
variable {T : Table} {V A : Edge} {s i : ℕ}

def keep (T : Table) (i : ℕ) (A : Edge) := flag (T.K (insert i A))
def falls (T : Table) (i : ℕ) (A : Edge) := flag (T.dropHigh i A)
def dies (T : Table) (i : ℕ) (A : Edge) := flag (T.dropLow i A)

theorem marked_point (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) (ha : A ⊆ V.erase i) :
    let c := odds s
    let z := p (s+1)
    let D := disjointAvg (p s) (V.erase i)
    (c+1)*(T.keep i A * D T.mid A) +
      (c+1-2*z)*(T.falls i A * D (T.sameMid i) A) -
      c*(1-2*z)*(T.dies i A * D (T.loss c i) A) ≤
      (c+T.J s A-2*z*T.loss c i A)*T.Z s V (insert i A) := by
  have ha' := ha.trans (erase_subset ..)
  have hi' := insert_subset hi ha'
  have hC := odds_pos hs
  have hz : 0 ≤ 1-2*p (s+1) := by
    have h : p (s+1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 2 ≤ s+1 by omega))
    linarith
  have hk := (hd A ha').2
  have hn := ht.nested _ ha'
  have ht' := ht.nested _ hi'
  have he := ht.extend _ ha' i hi
  dsimp only [keep,falls,dies]
  by_cases h : T.K (insert i A)
  · have hZ := Z_middle hs hu ht hi' h
    have hid : V \ insert i A = V.erase i \ A := by ext; simp; grind
    unfold disjointAvg at hZ
    rw [hid] at hZ
    simp [loss,dropHigh,dropLow,J,Table.zero,h,hk h,ht' h,hn (hk h),flag]
    exact mul_le_mul_of_nonneg_left hZ (by positivity)
  by_cases hK : T.K A
  · have hZ := hd.marked_upgrade hs hu ht hi ha hK
    simp [loss,dropHigh,dropLow,J,Table.zero,h,hK,he hK,hn hK,flag]
    exact mul_le_mul_of_nonneg_left hZ (by linarith)
  by_cases hB : T.B A
  · by_cases hB' : T.B (insert i A)
    · simp [loss,dropHigh,dropLow,J,Table.zero,hK,h,hB,hB',flag]
      exact mul_nonneg hC.le (z_nonneg hs hu ht.legal ht.nested hi' hB')
    · have hZ := z_nonneg hs hu ht.legal ht.nested ha' hB
      have hZ' := hd.Z_diff hs hi ha
      have hl : T.loss (odds s) i A = odds s := by simp [loss,dropHigh,dropLow,hK,hB,hB',flag]
      rw [hl,hZ']
      simp [J,Table.zero,dropHigh,dropLow,flag,hB,hB',hK,h]
      linarith only [mul_nonneg hz (mul_nonneg hC.le hZ)]
  · simp [J,Table.zero,loss,dropHigh,dropLow,flag,hK,h,hB]

theorem marked_score (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    let c := odds s
    let z := p (s+1)
    let Q := pair z (V.erase i)
    let D := disjointAvg (p s) (V.erase i)
    c*(T.beta (s+1) V i + c*T.eta (s+1) V i) +
      ((c+1)*Q (T.keep i) (D T.mid) +
        (c+1-2*z)*Q (T.falls i) (D (T.sameMid i)) -
        c*(1-2*z)*Q (T.dies i) (D (T.loss c i))) ≤ T.weightedScore s V := by
  obtain ⟨hp,hp',_⟩ := conditional_bias hs
  rw [hd.marked_identity hs hi]
  dsimp only
  apply add_le_add le_rfl
  unfold pair
  rw [← bern_mul,← bern_mul,← bern_mul,← bern_add,← bern_sub]
  exact bern_le hp.le hp'.le fun A ha => marked_point hs hu ht hi hd ha

end
end FixT.Table
