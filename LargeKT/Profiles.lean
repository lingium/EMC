module

public import LargeKT.UnitProfile

/-! Deterministic transfer from scalar price profiles to actual families. -/

@[expose] public section

open Filter Topology Finset

namespace LargeKT

noncomputable section

structure Prices (b : CriticalExample) where
  w : ℕ → ℝ
  σ : ℝ
  r : ℝ
  sorted : Antitone w
  normalized : NormalizedEnergy b.coreSize b.t w σ r

namespace Prices

variable {b : CriticalExample}

def energy (p : Prices b) := canonicalEnergy b.coreSize b.t p.w p.σ

def unitLoss (p : Prices b) := p.σ^2 + unitGap b.coreSize b.t p.w

def low (p : Prices b) := b.lowMass p.w p.r

theorem low_nonneg (p : Prices b) : 0 ≤ p.low := mass_nonneg ..

theorem unit_nonneg (p : Prices b) : 0 ≤ p.unitLoss := by
  exact add_nonneg (sq_nonneg _) (div_nonneg
    (sum_nonneg (fun i _ => unitCost_nonneg (p.w i))) (Nat.cast_nonneg _))

theorem clique_bound (p : Prices b) (hb : b.Regular) (hr : 3/4 ≤ p.r) :
    b.cliqueDefect ≤ 2 * (p.low + 64 * p.energy) := by
  apply (clique_price_return hb p.w hr).trans
  have he : priceError b.coreSize b.t p.w ≤ p.energy :=
    le_add_of_nonneg_left (sq_nonneg _)
  unfold low
  gcongr

theorem star_bound (p : Prices b) (hb : b.Regular)
    (hr : p.r < 1) (hn : b.n.choose b.k ≤ 10 * (b.n - b.t).choose b.k) :
    b.tailDensity ≤ 10 * (p.low + 64 * (24 * p.unitLoss)) := by
  apply (tail_price_return hb p.w p.normalized.external_nonneg hn).trans
  have hp := b.ht
  have hh := unit_profile_bound p.sorted b.prefix_le (by omega)
  have he : p.σ^2 + priceError b.coreSize b.t p.w = 1 :=
    p.normalized.boundary.resolve_left hr.ne
  have ha : |priceError b.coreSize b.t p.w - 1| = p.σ^2 := by
    rw [abs_of_nonpos (by linarith [sq_nonneg p.σ])]
    linarith
  rw [ha] at hh
  have hbound : priceError b.coreSize b.t (stepError b.t p.w) ≤ 24 * p.unitLoss := by
    unfold unitLoss
    linarith [sq_nonneg p.σ]
  unfold low
  gcongr

end Prices

variable {b : ℕ → CriticalExample} {p : ∀ j, Prices (b j)}

/-- Two possible limits for the normalized price profiles. -/
def CliquePhase (p : ∀ j, Prices (b j)) :=
  Tendsto (fun j => (p j).r) atTop (𝓝 1) ∧ Tendsto (fun j => (p j).energy) atTop (𝓝 0)

def StarPhase (p : ∀ j, Prices (b j)) :=
  Tendsto (fun j => (p j).r) atTop (𝓝 0) ∧ Tendsto (fun j => (p j).unitLoss) atTop (𝓝 0)

theorem sigma_vanishes (h : CliquePhase p ∨ StarPhase p) :
    Tendsto (fun j => (p j).σ) atTop (𝓝 0) := by
  have hs : Tendsto (fun j => (p j).σ^2) atTop (𝓝 0) := by
    rcases h with h | h
    · exact squeeze_zero (fun j => sq_nonneg _) (fun j =>
        le_add_of_nonneg_right (priceError_nonneg (b j).coreSize (b j).t (p j).w)) h.2
    · exact squeeze_zero (fun j => sq_nonneg _)
        (fun j => le_add_of_nonneg_right (div_nonneg
          (sum_nonneg (fun i _ => unitCost_nonneg ((p j).w i))) (Nat.cast_nonneg _))) h.2
  have he (j : ℕ) := Real.sqrt_sq (p j).normalized.gaussian_nonneg
  simpa only [he, Real.sqrt_zero] using hs.sqrt

theorem price_phase_return (hb : ResidualSequence b)
    (h : CliquePhase p ∨ StarPhase p) (hl : Tendsto (fun j => (p j).low) atTop (𝓝 0)) :
    Tendsto (fun j => (b j).cliqueDefect) atTop (𝓝 0) ∨
    Tendsto (fun j => (b j).tailDensity) atTop (𝓝 0) := by
  rcases h with h | h
  · left
    have ht := (hl.add (h.2.const_mul 64)).const_mul 2
    simp only [mul_zero, add_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun j => (hb j).2.2.defect_pos.le) ?_ ht
    filter_upwards [h.1.eventually_const_lt (by norm_num : (3:ℝ)/4 < 1)] with j hj
    exact (p j).clique_bound (hb j).2.2.toRegular hj.le
  · right
    have ht := (hl.add ((h.2.const_mul 24).const_mul 64)).const_mul 10
    simp only [mul_zero, add_zero] at ht
    have h0 (j : ℕ) : 0 ≤ (b j).tailDensity := by rw [tail_density_eq]; exact mass_nonneg ..
    refine squeeze_zero' (Eventually.of_forall h0) ?_ ht
    filter_upwards [h.1.eventually_lt_const zero_lt_one, hb.tail_denominator] with j hj hn
    exact (p j).star_bound (hb j).2.2.toRegular hj hn

end

end LargeKT
