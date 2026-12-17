module

public import LargeKT.Fibers

/-! Scalar stability is independent of the family. Only an unlabelled
scalar success probability occurs in its hypotheses. -/

@[expose] public section

open Filter Topology Finset

namespace LargeKT

noncomputable section

def activeLabels (N : ℕ) (w : ℕ → ℝ) := (range N).filter (fun i => w i ≠ 0)

/-- Windows of expected length L have L²/k and L/t tending to zero. -/
def SparseWindows (k t : ℕ → ℕ) (w : ℕ → ℕ → ℝ) : Prop :=
  let L := fun j => (#(activeLabels (k j * t j - 1) (w j)) : ℝ) / t j
  Tendsto (fun j => (L j)^2 / (k j : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun j => L j / (t j : ℝ)) atTop (𝓝 0)

/-- The finite-slice version of the two-phase problem. It has no hypergraph inputs. -/
def ScalarStability : Prop :=
  ∀ (k t n : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (σ r h : ℕ → ℝ),
    Tendsto k atTop atTop → Tendsto t atTop atTop →
    (∀ j, k j * t j ≤ n j) →
    Tendsto (fun j => ((n j - k j * t j : ℕ) : ℝ) / t j)
      atTop (𝓝 (-Real.log (1 - Real.exp (-1)))) →
    SparseWindows k t w →
    (∀ j, NormalizedEnergy (k j * t j - 1) (t j) (w j) (σ j) (r j)) →
    Tendsto h atTop (𝓝 0) →
    (∀ x < 1 - Real.exp (-1), ∀ᶠ j in atTop, x <
      av (slice (n j) (k j)) (fun E =>
        success (σ j) (rowScore (k j * t j - 1) (t j) (w j) (r j) E + h j))) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((Tendsto (r ∘ φ) atTop (𝓝 1) ∧
        Tendsto (fun j => canonicalEnergy (k (φ j) * t (φ j) - 1) (t (φ j))
          (w (φ j)) (σ (φ j))) atTop (𝓝 0)) ∨
       (Tendsto (r ∘ φ) atTop (𝓝 0) ∧
        Tendsto (fun j => σ (φ j)^2 + unitGap (k (φ j) * t (φ j) - 1)
          (t (φ j)) (w (φ j))) atTop (𝓝 0)))

/-- The assertion to obtain from actual finite endpoint types. -/
def PriceApproximation : Prop :=
  ∀ b, ResidualSequence b → ∃ (p : ∀ j, Prices (b j)) (h e : ℕ → ℝ),
    SparseWindows (fun j => (b j).k) (fun j => (b j).t) (fun j => (p j).w) ∧
    Tendsto h atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, (p j).Covers (h j) (e j)

theorem lower_success {b : ℕ → CriticalExample} (hb : ResidualSequence b)
    {p : ∀ j, Prices (b j)} {h e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hc : ∀ᶠ j in atTop, (p j).Covers (h j) (e j)) :
    ∀ x < 1 - Real.exp (-1), ∀ᶠ j in atTop, x < (p j).probability (h j) := by
  intro x hx
  have hlim := (critical_limits hb.escapes).2.1.sub he
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt hx, hc] with j hj hp
  have hex : clique (b j).k (b j).t < #(b j).F := (le_max_left ..).trans_lt (b j).excess
  have hm := hp.total
  rw [mass, inter_eq_right.mpr (b j).uniform, card_slice] at hm
  have hle := div_le_div_of_nonneg_right (Nat.cast_le.mpr hex.le) (b j).total_pos.le
  exact hj.trans_le (sub_le_iff_le_add'.mpr (hle.trans hm))

theorem dichotomy_of_scalar_stability (ha : PriceApproximation) (hs : ScalarStability) :
    EndpointDichotomy := by
  intro b hb
  obtain ⟨p, h, e, hw, hh, he, hc⟩ := ha b hb
  obtain ⟨φ, hm, hph⟩ := hs (fun j => (b j).k) (fun j => (b j).t) (fun j => (b j).n)
    (fun j => (p j).w) (fun j => (p j).σ) (fun j => (p j).r) h
    hb.escapes.1 hb.escapes.2 (fun j => (b j).hn) (critical_limits hb.escapes).1 hw
    (fun j => (p j).normalized) hh (lower_success hb he hc)
  let p' : ∀ j, Prices ((b ∘ φ) j) := fun j => p (φ j)
  have hph' : CliquePhase p' ∨ StarPhase p' := hph
  have hσ := sigma_vanishes hph'
  have hlow := Prices.Covers.low_tendsto (p := p') (h := h ∘ φ) (e := e ∘ φ)
    (hm.tendsto_atTop.eventually hc) (hh.comp hm.tendsto_atTop) (he.comp hm.tendsto_atTop) hσ
  exact ⟨φ, hm, price_phase_return (hb.subseq hm) hph' hlow⟩

theorem existence_of_price_and_scalar_results (ha : PriceApproximation) (hs : ScalarStability) :
    LargeParameterEMC :=
  existence_of_dichotomy (dichotomy_of_scalar_stability ha hs)

end

end LargeKT
