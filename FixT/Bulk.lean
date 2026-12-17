module

public import FixT.PriceSum

/-! A common finite-dimensional upper bound, and its limit as the
underlying support changes. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology
namespace FixT.Quartic.Params
noncomputable section
variable (P : Params) {s : ℕ}

def core (r low high a v n μ R : ℝ) :=
  let g := P.g
  let τ := v+(r-1)*n
  let σ := v+(r^2-1)*n
  let term := (1+g*(1-g)-g^3)*v + g^3*R + (g⁻¹^2-(1-g)-g^3)*μ^2
  P.α^2*low + P.K*high + P.M*a +
    (2*P.α+g*(1-g)*P.C)*(-μ/g) + (1+P.Ω)*term + P.Ω*P.H^2*R +
    (2*P.β-P.lambda*P.C+P.h-2*P.Ω*P.A^2)*τ +
    (P.β^2+2*P.δ*(P.α+g*P.C)+P.Ω*P.A^2)*σ -
    2*P.δ*(1-g^2)*μ*(σ/g) + 3*P.δ^2*σ^2

def atTable (s : ℕ) (V : Edge) (T : Table) (r : ℝ) :=
  P.core r (prob (s+1) V T.zero) (prob (s+1) V T.K) (prob (s+1) V T.middleRow)
    (T.linearEnergy s V) (T.negVar s V) (T.meanJ s V) (T.secondMoment s V)

def atLimit (b : Chain s) (r : ℝ) :=
  P.core r (baseMass s*b.ell) (x (s+1)*b.ell) b.a b.v b.negEnergy
    (p s*rho s*b.ell) (secondParam s*b.ell)

theorem finite_price (hs : 3 ≤ s) (hu : Upper s) {T : Table} {V : Edge}
    (ht : Standard (s+1) V T) (hv : P.Valid) (hg : P.g = p s) (hc : P.C = odds s)
    {r d pp pn U L : ℝ} (h : P.Local s V T r d pp pn U L) :
    let v := T.linearEnergy s V
    let n := T.negVar s V
    0 ≤ P.atTable s V T r + pp*(v-n)+pn*n-L*(U*(v-n)-Trunc.third (p s) V (T.w s V))+
      P.shift s V T r d + bern (p (s+1)) V (P.extra T s V) := by
  have h₀ := P.weighted_expectation hs hu ht hv hg hc (T.reweight s V r)
  have h₁ := adjust_sum hs hg h
  obtain ⟨h₂,h₃⟩ := T.reweight_moments hs V r
  have hp := (probs hs).1
  have h₄ : (∑ i ∈ V, T.reweight s V r i ^ 2) =
      (T.linearEnergy s V + (r^2-1)*T.negVar s V)/p s := (eq_div_iff hp.ne').mpr ((mul_comm ..).trans h₃)
  dsimp only [base,remaining] at h₀
  have h₂' : p s * (∑ i ∈ V, T.reweight s V r i * Cube.slope (p (s+1)) V (T.J s) i) =
      T.linearEnergy s V+(r-1)*T.negVar s V := h₂
  rw [hg,h₂',h₃,h₄] at h₀
  dsimp only [atTable,core]
  rw [hg] at h₁ ⊢
  linarith only [h₀,h₁]

theorem core_limit (hs : 3 ≤ s) (b : Chain s) (r : ℝ) :
    Converges (fun n => P.atTable s (b.V n) (b.T n) r) (P.atLimit b r) := by
  obtain ⟨hk,hd⟩ := b.levels
  have hm := b.mean_limit hs
  have hv := b.v_limit hs
  have hn := b.neg_limit hs
  have hσ := hv.add (hn.const_mul (r^2-1))
  have hτ := hv.add (hn.const_mul (r-1))
  have ht := ((hv.const_mul (1+P.g*(1-P.g)-P.g^3)).add (b.second_limit.const_mul (P.g^3))).add
    ((hm.pow 2).const_mul (P.g⁻¹^2-(1-P.g)-P.g^3))
  have h₀ := ((hd.const_mul (P.α^2)).add (hk.const_mul P.K)).add (b.middle_limit.const_mul P.M)
  have h₁ := ((h₀.add ((hm.neg.div_const P.g).const_mul (2*P.α+P.g*(1-P.g)*P.C))).add
    (ht.const_mul (1+P.Ω))).add (b.second_limit.const_mul (P.Ω*P.H^2))
  have h₂ := (h₁.add (hτ.const_mul (2*P.β-P.lambda*P.C+P.h-2*P.Ω*P.A^2))).add
    (hσ.const_mul (P.β^2+2*P.δ*(P.α+P.g*P.C)+P.Ω*P.A^2))
  exact (h₂.sub ((hm.const_mul (2*P.δ*(1-P.g^2))).mul (hσ.div_const P.g))).add
    ((hσ.pow 2).const_mul (3*P.δ^2))

end
end FixT.Quartic.Params
