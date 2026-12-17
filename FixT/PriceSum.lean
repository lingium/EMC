module

public import FixT.Price
public import FixT.TruncThirdLimit

/-! Summation of two coordinate bounds. The optional tangent term retains
the cubic moment of the increasing weights. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology
namespace FixT.Quartic.Params
noncomputable section
variable {s : ℕ} {P : Params} {T : Table} {V : Edge}

def shift (P : Params) (s : ℕ) (V : Edge) (T : Table) (r d : ℝ) :=
  let u := T.reweight s V r
  P.adjustment T s V u + 2*P.κ*d*pair (p (s+1)) V (lin (p s) V u) T.mid

def cubicAdjust (U L v n t : ℝ) := L*(U*(v-n)-U^3*t)

def Local (P : Params) (s : ℕ) (V : Edge) (T : Table) (r d pp pn U L : ℝ) : Prop :=
  ∀ i ∈ V,
    (0 < T.w s V i → P.item s V T 1 d i ≤ pp-L*(U-T.w s V i)) ∧
    (T.w s V i < 0 → P.item s V T r d i ≤ pn)

theorem coord_bound (hg : P.g = p s) {r d pp pn U L : ℝ}
    (h : P.Local s V T r d pp pn U L) {i} (hi : i ∈ V) :
    let w := T.w s V i
    let u := T.reweight s V r i
    P.coord T s V (T.reweight s V r) i ≤
      pp*(w^2-(min w 0)^2)+pn*(min w 0)^2 -
      L*(U*(w^2-(min w 0)^2)-(max w 0)^3) +
        2*P.κ*d*(u*T.midSlope s V i) := by
  let w := T.w s V i
  let m := T.midSlope s V i
  let k := T.rate s V P.θ i
  have he (R) : P.contribution (R*w) w (P.lambda*k+P.sM*m) =
      P.item s V T R d i*w^2 + 2*P.κ*d*(R*w*m) := P.contribution_identity ..
  rw [coord,P.cost_slope hg]
  change P.contribution (scaleSlope r w) w (P.lambda*k+P.sM*m) ≤
    pp*(w^2-(min w 0)^2)+pn*(min w 0)^2 -
      L*(U*(w^2-(min w 0)^2)-(max w 0)^3)+2*P.κ*d*(scaleSlope r w*m)
  rcases lt_trichotomy w 0 with hw|hw|hw
  · rw [scaleSlope,ite_eq_left hw,he,min_eq_left hw.le,max_eq_right hw.le]
    linarith only [mul_le_mul_of_nonneg_right ((h i hi).2 hw) (sq_nonneg w)]
  · simp [hw,scaleSlope,contribution]
  · have he₁ := he 1
    rw [one_mul] at he₁
    rw [scaleSlope,ite_eq_right hw.not_gt,he₁,min_eq_right hw.le,max_eq_left hw.le]
    have hh : P.item s V T 1 d i ≤ pp-L*(U-w) := (h i hi).1 hw
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg w)]

theorem adjust_sum (hs : 3 ≤ s) (hg : P.g = p s)
    {r d pp pn U L : ℝ} (h : P.Local s V T r d pp pn U L) :
    let u := T.reweight s V r
    let w := T.w s V
    let v := T.linearEnergy s V
    let n := T.negVar s V
    P.adjustment T s V u + P.g*(∑ i ∈ V, P.coord T s V u i) ≤
      pp*(v-n)+pn*n-L*(U*(v-n)-Trunc.third (p s) V w)+P.shift s V T r d := by
  obtain ⟨hz,hz',he,hgp,_⟩ := conditional_bias hs
  have hh := sum_le_sum (s := V) fun _ hi => coord_bound hg h hi
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
  have hv : T.linearEnergy s V = p s*∑ i ∈ V, T.w s V i^2 := energy_sum hz hz' he _ _
  dsimp only [shift]
  rw [lin_pair hz hz' he,hg,hv]
  unfold Table.midSlope at hh
  dsimp only [Table.negVar,Trunc.negative,Trunc.third]
  linarith only [mul_le_mul_of_nonneg_left hh hgp.le]

end
end FixT.Quartic.Params
