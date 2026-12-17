module

public import FixT.RateGradient

/-! Lower bound on an increasing coordinate. Only the full one-section of
the middle event is needed in the upper estimate of the cross term. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Table
noncomputable section
variable {s i : ℕ} {V A : Edge} {T : Table} {θ : ℝ}

def oneDeficit (T : Table) (s i : ℕ) (A : Edge) := 1-T.J s (insert i A)
def oneMid (T : Table) (i : ℕ) (A : Edge) := T.mid (insert i A)
def majorant (T : Table) (s i : ℕ) (θ : ℝ) (A : Edge) :=
  T.oneDeficit s i A + (1-θ)*(1-p s)*odds s*T.oneMid i A

theorem Up.positive_point (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Up V i) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (ha : A ⊆ V.erase i) :
    let m := disjointAvg (p s) (V.erase i) T.mid A
    let z := T.Z s V (insert i A)
    let D := diff i (T.J s) A
    let H := (D + θ*diff i T.mid A)*z + θ*(D*m)
    0 ≤ H ∧ (D-(1-θ)*odds s*T.oneMid i A)*m ≤ H := by
  let m := disjointAvg (p s) (V.erase i) T.mid A
  let z := T.Z s V (insert i A)
  obtain ⟨_,_,_,hg,hg'⟩ := conditional_bias hs
  have hm : 0 ≤ m := (bern_const ..).ge.trans (bern_le hg.le hg' fun _ _ => flag_nonneg _)
  have hc := odds_pos hs
  have ha' := ha.trans (erase_subset ..)
  obtain ⟨hb,hk⟩ := hd A ha'
  have hs' := insert_subset hi ha'
  have hz (h : T.B (insert i A)) : 0 ≤ z := z_nonneg hs hu ht.legal ht.nested hs' h
  have he (h : T.K (insert i A)) : m ≤ z := by
    have hh := Z_middle hs hu ht hs' h
    have hid : V \ insert i A = V.erase i \ A := by ext; simp; grind
    unfold disjointAvg at hh
    rw [hid] at hh
    exact hh
  have hh := ht.nested _ ha'
  have hi' := ht.nested _ hs'
  dsimp only
  by_cases h1 : T.K (insert i A)
  · have h₁ := he h1
    have h₂ := hz (hi' h1)
    by_cases h2 : T.K A
    · simp [diff,J,zero,mid,oneMid,middleRow,h1,h2,hi' h1,hh h2,flag]
    by_cases h3 : T.B A
    · simp only [diff]
      simp [J,zero,mid,oneMid,middleRow,h1,h2,hi' h1,h3,flag]
      change 0 ≤ (1+-θ)*z+θ*m ∧ m ≤ (1+-θ)*z+θ*m
      constructor <;> linarith only [hm,mul_nonneg (sub_nonneg.mpr hθ') (sub_nonneg.mpr h₁)]
    simp [diff,J,zero,mid,oneMid,middleRow,h1,h2,hi' h1,h3,flag]
    unfold m z at *
    constructor <;> linarith only [mul_nonneg (add_nonneg zero_le_one hc.le) hm,
      mul_nonneg (add_nonneg zero_le_one hc.le) (sub_nonneg.mpr h₁),
      mul_nonneg hθ (mul_nonneg (add_nonneg zero_le_one hc.le) hm)]
  have h2 := mt hk h1
  by_cases h3 : T.B (insert i A)
  · have h₁ := hz h3
    have h₀ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ') hc.le) hm
    by_cases h4 : T.B A
    · simp [diff,J,zero,mid,oneMid,middleRow,h1,h2,h3,h4,flag]
      unfold m at h₀
      linarith
    simp [diff,J,zero,mid,oneMid,middleRow,h1,h2,h3,h4,flag]
    unfold m z at *
    constructor <;> linarith only [mul_nonneg (add_nonneg hc.le hθ) h₁,
      mul_nonneg hθ (mul_nonneg hc.le hm)]
  have h4 := mt hb h3
  simp [diff,J,zero,mid,oneMid,middleRow,h1,h2,h3,h4,flag]

end
end FixT.Table
