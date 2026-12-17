module

public import FixT.WeightedMean

/-! Weighted quartic inequality on a finite cube. The correction at a coordinate
is left in undivided form, including when its Fourier coefficient is zero. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Quartic.Params
noncomputable section

variable {P : Params} {T : Table} {V : Edge} {s : ℕ}

def base (P : Params) (T : Table) (s : ℕ) (V : Edge) :=
  let v := T.linearEnergy s V
  let r := T.secondMoment s V
  let μ := T.meanJ s V
  let g := P.g
  let term := (1+g*(1-g)-g^3)*v + g^3*r + (g⁻¹^2-(1-g)-g^3)*μ^2
  P.α^2*prob (s+1) V T.zero + P.K*prob (s+1) V T.K + P.M*prob (s+1) V T.middleRow +
      (2*P.α+g*(1-g)*P.C)*(-μ/g) + (1+P.Ω)*term + P.Ω*P.H^2*r

theorem constants_le (hs : 3 ≤ s) (hv : P.Valid) (hg : P.g = p s) (V : Edge) (T : Table) :
    P.constants T s V ≤ P.base T s V := by
  obtain ⟨hz,hz',he,hgp,hu⟩ := conditional_bias hs
  have h := square_estimate hz hz' he hgp hu V (T.J s)
  unfold constants base
  rw [T.mean_Z hs,hg]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (add_nonneg zero_le_one hv.noise))) le_rfl
  unfold quadraticMean
  rw [hg]
  exact h

def contribution (P : Params) (u w costSlope : ℝ) :=
  2*P.δ*(1-P.g^2)*u^2*w + 2*P.β*P.δ*(1-P.g)*u^3 +
    P.δ^2*(1-4*P.g+P.g^2)*u^4 - u*costSlope

def coord (P : Params) (T : Table) (s : ℕ) (V : Edge) (u : ℕ → ℝ) (i : ℕ) :=
  P.contribution (u i) (Cube.slope (p (s+1)) V (T.J s) i)
    (Cube.slope (p (s+1)) V (P.cost T s V) i)

def adjustment (P : Params) (T : Table) (s : ℕ) (V : Edge) (u : ℕ → ℝ) :=
  P.κ * pair (p (s+1)) V (fun A => (lin (p s) V u A)^2) (fun A => P.C + T.J s A)

def remaining (P : Params) (T : Table) (s : ℕ) (V : Edge) (u : ℕ → ℝ) :=
  let s₁ := P.g*∑ i ∈ V, u i * Cube.slope (p (s+1)) V (T.J s) i
  let s₂ := P.g*∑ i ∈ V, u i^2
  (2*P.β-P.lambda*P.C+P.h-2*P.Ω*P.A^2)*s₁ +
    (P.β^2+2*P.δ*(P.α+P.g*P.C)+P.Ω*P.A^2)*s₂ -
    2*P.δ*(1-P.g^2)*T.meanJ s V*(∑ i ∈ V, u i^2) +
    3*P.δ^2*s₂^2 + P.adjustment T s V u + P.g * ∑ i ∈ V, P.coord T s V u i

set_option maxHeartbeats 900000 in
theorem average (hs : 3 ≤ s) (hg : P.g = p s) (V : Edge) (T : Table) (u : ℕ → ℝ) :
    bern (p (s+1)) V (P.atRow T s V (lin (p s) V u)) =
      P.constants T s V + P.remaining T s V u := by
  obtain ⟨hz,hz',he,hgp,_⟩ := conditional_bias hs
  have hu : p s < 1 := by linarith [(probs hs).2.1,(probs hs).2.2]
  have h₁ := scaled_linear_pair hz hz' he hgp hu V u (T.J s)
  have h₂ := response_sq_pair hz hz' he hgp hu V u (T.J s)
  change pair _ _ _ (T.Z s V) = _ at h₁
  change pair _ _ _ (T.Z s V) + _ = _ at h₂
  rw [mean_expansion, hg, h₁, h₂, lin_mean he, lin_second he,
    lin_third he,lin_fourth he,lin_pair hz hz' he,lin_pair hz hz' he]
  have hsum : ∑ i ∈ V, P.coord T s V u i =
      2*P.δ*(1-P.g^2)*(∑ i ∈ V, (u i)^2*Cube.slope (p (s+1)) V (T.J s) i) +
      2*P.β*P.δ*(1-P.g)*(∑ i ∈ V, (u i)^3) +
      P.δ^2*(1-4*P.g+P.g^2)*(∑ i ∈ V, (u i)^4) -
      ∑ i ∈ V, u i * Cube.slope (p (s+1)) V (P.cost T s V) i := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold coord contribution; ring
  unfold remaining
  rw [hsum,hg]
  unfold Table.meanJ A adjustment
  ring

theorem weighted_expectation (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hv : P.Valid) (hg : P.g = p s) (hc : P.C = odds s) (u : ℕ → ℝ) :
    0 ≤ P.base T s V + P.remaining T s V u + bern (p (s+1)) V (P.extra T s V) := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have hh : bern (p (s+1)) V (fun X => -1 * P.extra T s V X) ≤
      bern (p (s+1)) V (P.atRow T s V (lin (p s) V u)) := by
    refine bern_le hz.le hz'.le fun X hx => ?_
    rw [neg_one_mul]
    exact row_nonneg hs hu ht hv hc _ X hx
  rw [bern_mul,average hs hg] at hh
  linarith only [hh,constants_le hs hv hg V T]

end
end FixT.Quartic.Params
