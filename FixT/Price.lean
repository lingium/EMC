module

public import FixT.Selection
public import FixT.TruncInitial
public import FixT.TruncBridge

/-! Common accounting for all weighted coordinate comparisons. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology
namespace FixT
noncomputable section

def scaleSlope (r x : ℝ) := if x < 0 then r*x else x

namespace Table

def midSlope (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  Cube.slope (p (s+1)) V T.mid i

def midRatio (T : Table) (s : ℕ) (V : Edge) (i : ℕ) := T.midSlope s V i / T.w s V i

def reweight (T : Table) (s : ℕ) (V : Edge) (r : ℝ) (i : ℕ) :=
  scaleSlope r (T.w s V i)

def negVar (T : Table) (s : ℕ) (V : Edge) :=
  Trunc.negative (p s) V (T.w s V)

variable {s : ℕ}

theorem reweight_moments (hs : 3 ≤ s) (T : Table) (V : Edge) (r : ℝ) :
    let w := T.w s V
    let u := T.reweight s V r
    let v := T.linearEnergy s V
    let n := T.negVar s V
    (p s*∑ i ∈ V, u i*w i) = v+(r-1)*n ∧
    (p s*∑ i ∈ V, u i^2) = v+(r^2-1)*n := by
  obtain ⟨hz,hz',he,_⟩ := conditional_bias hs
  dsimp only [reweight,w,negVar,Trunc.negative,linearEnergy]
  rw [energy_sum hz hz' he]
  constructor <;> rw [mul_left_comm _ (p s),← mul_add,mul_sum (a := _-1),← sum_add_distrib]
  all_goals
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold scaleSlope
    split
    · rw [min_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith)]; ring

end Table
namespace Quartic.Params
variable (P : Params)

def perWeight (r d w γ l : ℝ) :=
  2*P.δ*(1-P.g)*r^2*(1+P.g+r*P.β)*w +
    P.δ^2*(1-4*P.g+P.g^2)*r^4*w^2 - P.lambda*r*γ - (P.sM+2*P.κ*d)*r*l

def item (s : ℕ) (V : Edge) (T : Table) (r d : ℝ) (i : ℕ) :=
  P.perWeight r d (T.w s V i) (T.gamma s V P.θ i) (T.midRatio s V i)

theorem cost_slope {s : ℕ} (hg : P.g = p s) (T : Table) (V : Edge) (i : ℕ) :
    Cube.slope (p (s+1)) V (P.cost T s V) i =
      P.lambda * T.rate s V P.θ i + P.sM * T.midSlope s V i := by
  unfold Table.rate Table.midSlope Cube.slope
  have h : diff i (P.cost T s V) =
      fun A => P.lambda*diff i (fun X => P.tiltJ T s X*T.Z s V X) A +
        P.sM*diff i T.mid A := by
    funext A
    unfold diff cost Table.mid; ring
  rw [h,bern_add,bern_mul,bern_mul]
  unfold tiltJ Table.mid
  rw [hg]
  ring

theorem contribution_identity (r d w rate m : ℝ) :
    P.contribution (r*w) w (P.lambda*rate + P.sM*m) =
      P.perWeight r d w (rate/w) (m/w) * w^2 + 2*P.κ*d*(r*w*m) := by
  by_cases h : w = 0
  · subst w; simp [contribution]
  unfold contribution perWeight
  field_simp
  ring

end Quartic.Params
end
end FixT
