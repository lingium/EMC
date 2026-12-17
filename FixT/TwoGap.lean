module

public import FixT.UniformMass

/-! Joint spectral estimate for the two disjoint sections in B.2. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

theorem Cube.double_gap {z g : ℝ} (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (V : Edge) (P Q D I : Edge → ℝ) :
    let L := fun A => 6*P A-Q A+18*D A-6*I A
    let R := fun A => Q A+2*D A+6*I A
    gapForm z g V P D + gapForm z g V Q I ≤
      g*(1+g)*((variance z V L+19*variance z V R)/456) := by
  let L := fun A => 6*P A-Q A+18*D A-6*I A
  let R := fun A => Q A+2*D A+6*I A
  let F := fun A => D A+6*I A
  have h₁ := gap_square hz hz' he hg hg' V L D 19
  have h₂ := gap_square hz hz' he hg hg' V R F 1
  have h₃ : gapForm z g V L D - 19*gapForm z g V D D +
      (gapForm z g V R F-gapForm z g V F F) =
      6*(gapForm z g V P D+gapForm z g V Q I) := by
    simp only [gap_sum hz hz' he, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    unfold L R F
    simp only [coeff_sub,coeff_add,coeff_mul]
    ring
  change _ ≤ g*(1+g)*((variance z V L+19*variance z V R)/456)
  linarith only [h₁,h₂,h₃]

namespace Table

def linearRow (T : Table) (i : ℕ) (k e h j : ℝ) (A : Edge) :=
  k*T.keep i A + e*T.falls i A + h*T.dies i A + j*T.sameMid i A

def rowMoment (k e h j x y u v : ℝ) := k*x + e*y + h*u + j*v

variable {s i : ℕ} {T : Table} {V : Edge}

theorem row_eq (ht : Standard (s+1) V T) (hi : i ∈ V) (hd : T.Down V i) (k e h j : ℝ)
    {A : Edge} (ha : A ⊆ V.erase i) :
    (T.linearRow i k e h j A)*(T.linearRow i k e h j A) = T.linearRow i (k^2) (e^2) (h^2) (j^2) A ∧
    (T.linearRow i k e h j A)*T.dies i A = h*T.dies i A ∧
    (T.linearRow i k e h j A)*T.sameMid i A = j*T.sameMid i A := by
  have ha' := ha.trans (erase_subset ..)
  have hk := (hd _ ha').2
  have hb := (hd _ ha').1
  have he := ht.extend _ ha' i hi
  by_cases hK : T.K (insert i A)
  · simp [linearRow,keep,falls,dropHigh,dies,dropLow,sameMid,middleRow,flag,hK,hk hK,he (hk hK),sq]
  by_cases hK' : T.K A
  · simp [linearRow,keep,falls,dropHigh,dies,dropLow,sameMid,middleRow,flag,hK,hK',he hK',sq]
  by_cases hB : T.B (insert i A)
  · simp [linearRow,keep,falls,dropHigh,dies,dropLow,sameMid,middleRow,flag,hK,hK',hB,hb hB,sq]
  by_cases hB' : T.B A <;>
    simp [linearRow,keep,falls,dropHigh,dies,dropLow,sameMid,middleRow,flag,hK,hK',hB,hB',sq]

theorem row_mean (T : Table) (i : ℕ) (V : Edge) (z k e h j : ℝ) :
    bern z V (T.linearRow i k e h j) =
      rowMoment (bern z V (T.keep i)) (bern z V (T.falls i)) (bern z V (T.dies i))
        (bern z V (T.sameMid i)) k e h j := by
  unfold linearRow rowMoment
  simp only [bern_add,bern_mul]; ring

theorem row_variance (ht : Standard (s+1) V T) (hi : i ∈ V) (hd : T.Down V i)
    (z k e h j : ℝ) :
    let W := V.erase i
    variance z W (T.linearRow i k e h j) =
      Cap.variance (bern z W (T.keep i)) (bern z W (T.falls i)) (bern z W (T.dies i))
        (bern z W (T.sameMid i)) k e h j := by
  have hh := bern_congr (p := z) (U := V.erase i)
    (fun _ ha => (row_eq ht hi hd k e h j ha).1)
  dsimp only
  rw [variance,pair,hh,row_mean,row_mean]
  rfl

end Table
end
end FixT
