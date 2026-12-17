module

public import FixT.TwoGap

/-! The simultaneous section comparison without square roots. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

namespace Cap
def jointVar (g C k e h j : ℝ) :=
  let Q := 1+g
  let u := 1-g
  let M := Q*(1+C)
  (variance k e h j (5*M) (-6*u*C-Q*C-u) (18-6*u*C^2) (-6) +
    19*variance k e h j M (Q*C+u) 2 6)/456

def jointFloor (g C m k e h j : ℝ) :=
  let Q := 1+g
  let u := 1-g
  let M := Q*(1+C)
  Q*C*m + (1-g^2)*((M*k-u*C*e-u*C^2*h)*h + (M*k+(Q*C+u)*e)*j) -
    g^2*u*C^2*h - g*Q*jointVar g C k e h j

end Cap

namespace Table
variable {s i : ℕ} {T : Table} {V : Edge}

def sectionPair (g z : ℝ) (V : Edge) (P Q D I : Edge → ℝ) :=
  pair z V P (disjointAvg g V D) + pair z V Q (disjointAvg g V I)

theorem joint_upper (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    let g := p s
    let z := p (s+1)
    let C := odds s
    let M := (1+g)*(1+C)
    sectionPair g z (V.erase i)
      (T.linearRow i M (-(1-g)*C) (-(1-g)*C^2) 0)
      (T.linearRow i M ((1+g)*C+(1-g)) 0 0) (T.dies i) (T.sameMid i) ≤
      (1+g)*(T.weightedScore s V-C*T.downSize s V i) := by
  obtain ⟨hz,hz',hgz,hg,_⟩ := conditional_bias hs
  let W := V.erase i
  let z := p (s+1)
  let g := p s
  let C := odds s
  let M := (1+g)*(1+C)
  let N := T.loss C i
  let K := T.keep i
  let I := T.sameMid i
  let E := T.falls i
  let D := T.dies i
  let B := fun A => M*K A-(1-g)*C*N A
  let F := fun A => M*K A+((1+g)*C+(1-g))*E A
  have he₁ : T.linearRow i M (-(1-g)*C) (-(1-g)*C^2) 0 = B := by
    funext A
    unfold B N K linearRow loss falls dies; ring
  have he₂ : T.linearRow i M ((1+g)*C+(1-g)) 0 0 = F := by
    funext A; simp [linearRow,F,K,E]
  have hM (A) : disjointAvg g W T.mid A = disjointAvg g W I A + disjointAvg g W D A := by
    unfold disjointAvg
    rw [← bern_add]
    exact bern_congr fun _ ha => (hd.split_M ht hi (ha.trans (sdiff_subset ..))).1
  have he₃ : sectionPair g z W B F D I =
      M * pair z W K (disjointAvg g W T.mid) +
      ((1+g)*C+(1-g))*pair z W E (disjointAvg g W I) -
      (1-g)*C*pair z W D (disjointAvg g W N) := by
    rw [self_adjoint hz hz' hgz W D N]
    unfold sectionPair pair
    rw [← bern_add, ← bern_mul, ← bern_mul, ← bern_mul, ← bern_add, ← bern_sub]
    apply bern_congr
    intro A _
    rw [hM]
    unfold B F
    ring
  have h₁ : (1+g)*(C+1-2*z) = (1+g)*C+(1-g) := by
    have hh : (1+g)*z = g := p_mul hs
    linarith
  have h₂ : (1+g)*(C*(1-2*z)) = (1-g)*C := by
    have hh : (1+g)*z = g := p_mul hs
    linarith only [congrArg (· * C) hh]
  have h := marked_score hs hu ht hi hd
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+p s by positivity)
  dsimp only
  rw [he₁,he₂,he₃]
  dsimp only [M,K,E,D,I,N,C,g,z,W,downSize] at h₁ h₂ h' ⊢
  linarith only [h',congrArg (fun a => a*pair (p (s+1)) (V.erase i) (T.falls i)
    (disjointAvg (p s) (V.erase i) (T.sameMid i))) h₁,congrArg (fun a => a*pair (p (s+1))
    (V.erase i) (T.dies i) (disjointAvg (p s) (V.erase i) (T.loss (odds s) i))) h₂]

theorem joint_estimate (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    let g := p s
    let z := p (s+1)
    let C := odds s
    let W := V.erase i
    Cap.jointFloor g C (T.downSize s V i) (bern z W (T.keep i)) (bern z W (T.falls i))
      (bern z W (T.dies i)) (bern z W (T.sameMid i)) ≤ (1+g)*T.weightedScore s V := by
  obtain ⟨hz,hz',hgz,hg,hg'⟩ := conditional_bias hs
  let W := V.erase i
  let z := p (s+1)
  let g := p s
  let C := odds s
  let M := (1+g)*(1+C)
  let D := T.dies i
  let I := T.sameMid i
  let B := T.linearRow i M (-(1-g)*C) (-(1-g)*C^2) 0
  let F := T.linearRow i M ((1+g)*C+(1-g)) 0 0
  let L := T.linearRow i (5*M) (-6*(1-g)*C-(1+g)*C-(1-g)) (18-6*(1-g)*C^2) (-6)
  let R := T.linearRow i M ((1+g)*C+(1-g)) 2 6
  have hL : (fun A => 6*B A-F A+18*D A-6*I A) = L := by
    funext A
    unfold L B F I D linearRow
    ring
  have hR : (fun A => F A+2*D A+6*I A) = R := by
    funext A
    unfold R F I D linearRow
    ring
  have hvar : (variance z W L + 19*variance z W R)/456 =
      Cap.jointVar g C (bern z W (T.keep i)) (bern z W (T.falls i)) (bern z W D) (bern z W I) := by
    unfold L R W
    rw [row_variance ht hi hd,row_variance ht hi hd]
    rfl
  have hbd : pair z W B D = -(1-g)*C^2*bern z W D := by
    rw [pair, ← bern_mul]
    exact bern_congr fun _ ha => (row_eq ht hi hd M (-(1-g)*C) (-(1-g)*C^2) 0 ha).2.1
  have hfi : pair z W F I = 0 := by
    refine (bern_congr ?_).trans (bern_const ..)
    intro A ha
    exact (row_eq ht hi hd M ((1+g)*C+(1-g)) 0 0 ha).2.2.trans (zero_mul _)
  have hB : bern z W B =
      M*bern z W (T.keep i)-(1-g)*C*bern z W (T.falls i)-(1-g)*C^2*bern z W D := by
    unfold B D; rw [row_mean,rowMoment]; ring
  have hF : bern z W F =
      M*bern z W (T.keep i)+((1+g)*C+(1-g))*bern z W (T.falls i) := by
    unfold F; rw [row_mean,rowMoment]; ring
  have hh := double_gap hz hz' hgz hg.le hg' W B F D I
  dsimp only at hh
  rw [hL,hR,hvar,gapForm,gapForm,hbd,hfi,hB,hF] at hh
  have hsc : sectionPair g z W B F D I ≤ (1+g)*(T.weightedScore s V-C*T.downSize s V i) :=
    joint_upper hs hu ht hi hd
  unfold sectionPair at hsc
  dsimp only [Cap.jointFloor]
  dsimp only [M,D,I,g,z,C,W] at hh hsc
  linarith only [hh,hsc]

end Table
end
end FixT
