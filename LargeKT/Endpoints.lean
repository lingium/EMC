module

public import LargeKT.Counterexample
public import LargeKT.SmallClique
public import LargeKT.Sparse
public import LargeKT.StarLift

/-! Two small-defect theorems and the remaining strict counterexamples. -/

@[expose] public section

open Finset Filter Topology

namespace LargeKT

variable {n k t : ℕ} {H : Edge} {F : Family}

/-- Small tail density implies the exact star bound. The head set is arbitrary. -/
theorem small_star (hk : 2 ≤ k) (ht : 1000 ≤ t) (hn : k * t ≤ n)
    (hu : n ≤ k * t + t - 2) (hf : F ⊆ slice n k) (hfree : ¬ HasMatching F t)
    (hH : H ⊆ range n) (hh : #H = t - 1)
    (hsmall : (t : ℝ) * mass ((range n \ H).powersetCard k) F ≤ 1 / 1000) :
    #F ≤ star n k t :=
  small_star_of_variance hk (by omega) hn hu (d := t / 2 - 1) (by omega) hf hfree hH hh
    hsmall (small_star_variance hk ht hn hH hh hsmall)

/-- The numerical conditions shared by all rows near the crossing. -/
structure CriticalExample.Regular (b : CriticalExample) : Prop where
  large : 1000 ≤ b.t
  window : b.inWindow
  cliqueRatio : 25 * b.n.choose b.k ≤ 41 * clique b.k b.t

structure Residual (b : CriticalExample) : Prop extends b.Regular, b.Ordinary where
  cliqueLower : (1 : ℝ) / 5 < ((b.t - 1 : ℕ) : ℝ) * b.cliqueDefect
  starLower : ∀ H ⊆ range b.n, #H = b.t - 1 →
    (1 : ℝ) / 1000 < b.t * mass ((range b.n \ H).powersetCard b.k) b.F

theorem residual_of_ratio {b : CriticalExample} (hr : b.Regular) (ho : b.Ordinary) : Residual b := by
  have hl := hr.large
  have hw := hr.window
  have hc := hr.cliqueRatio
  have hex := b.excess
  rw [bound, max_lt_iff] at hex
  refine ⟨hr, ho, ?_, ?_⟩
  · exact lt_of_not_ge fun h => hex.1.not_ge (small_clique b.hk b.ht b.hn
      rfl b.uniform b.shifted ho.free h hc)
  · intro H hH hh
    have hu : b.n ≤ b.k * b.t + b.t - 2 := by unfold CriticalExample.inWindow at hw; omega
    exact lt_of_not_ge fun h => hex.2.not_ge (small_star b.hk hl b.hn hu
      b.uniform ho.free hH hh h)

theorem Escapes.regular {b : ℕ → CriticalExample} (hb : Escapes b) :
    ∀ᶠ j in atTop, (b j).Regular := by
  have hα : (25 : ℝ) / 41 < 1 - Real.exp (-1) := by
    have he := abs_le.mp (Real.exp_bound (x := -1) (n := 7) (by norm_num) (by decide))
    norm_num [sum_range_succ, Nat.factorial] at he
    linarith
  filter_upwards [hb.2.eventually (eventually_ge_atTop 1000), hb.window,
    (critical_limits hb).2.1.eventually_const_lt hα] with j hlarge hw hc
  refine ⟨hlarge, hw, ?_⟩
  have hkn := (Nat.le_mul_of_pos_right (b j).k (by omega : 0 < (b j).t)).trans (b j).hn
  have hp : (0 : ℝ) < (b j).n.choose (b j).k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have h := (div_lt_div_iff₀ (by norm_num) hp).mp hc
  rw [mul_comm _ 41] at h
  exact_mod_cast h.le

def ResidualSequence (b : ℕ → CriticalExample) : Prop :=
  ∀ j, j^200 ≤ (b j).k ∧ j^200 ≤ (b j).t ∧ Residual (b j)

theorem ResidualSequence.escapes {b : ℕ → CriticalExample} (hb : ResidualSequence b) :
    Escapes b :=
  ⟨tendsto_atTop_mono (fun j => (Nat.le_self_pow (by decide : 200 ≠ 0) j).trans (hb j).1)
      tendsto_id,
    tendsto_atTop_mono (fun j => (Nat.le_self_pow (by decide : 200 ≠ 0) j).trans (hb j).2.1)
      tendsto_id⟩

theorem ResidualSequence.subseq {b : ℕ → CriticalExample} (hb : ResidualSequence b)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ResidualSequence (b ∘ φ) := by
  intro j
  have hj := Nat.pow_le_pow_left (hφ.id_le j) 200
  exact ⟨hj.trans (hb _).1, hj.trans (hb _).2.1, (hb _).2.2⟩

/-- The existence assertion is equivalent to exclusion of all sequences
that escape both small-defect arguments. -/
theorem largeParameterEMC_iff_no_residual_sequence :
    LargeParameterEMC ↔ ¬ ∃ b, ResidualSequence b := by
  constructor
  · rintro h ⟨b, hb⟩
    exact largeParameterEMC_iff_no_window_sequence.mp h
      ⟨b, fun j => ⟨(hb j).1, (hb j).2.1, (hb j).2.2.window, (hb j).2.2.toOrdinary⟩⟩
  · intro h
    by_contra hf
    obtain ⟨b, he, ho, hb⟩ := examples_of_failure hf (fun j => j ^ 200)
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp he.regular
    apply h
    refine ⟨fun j => b (j + j₀), fun j => ?_⟩
    have hp := Nat.pow_le_pow_left (Nat.le_add_right j j₀) 200
    exact ⟨hp.trans (hb _).1, hp.trans (hb _).2, residual_of_ratio (hj₀ _ (Nat.le_add_left ..)) (ho _)⟩

/-- Final subsequence argument. The three analytical inputs are explicit premises. -/
theorem existence_of_endpoint_results
    (dichotomy : ∀ b, ResidualSequence b → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (fun j => (b (φ j)).cliqueDefect) atTop (𝓝 0) ∨
       Tendsto (fun j => (b (φ j)).tailDensity) atTop (𝓝 0)))
    (noClique : ∀ b, ResidualSequence b →
      ¬ Tendsto (fun j => (b j).cliqueDefect) atTop (𝓝 0))
    (noStar : ∀ b, ResidualSequence b →
      ¬ Tendsto (fun j => (b j).tailDensity) atTop (𝓝 0)) :
    LargeParameterEMC := by
  apply largeParameterEMC_iff_no_residual_sequence.mpr
  rintro ⟨b, hb⟩
  obtain ⟨φ, hm, h⟩ := dichotomy b hb
  exact h.elim (noClique _ (hb.subseq hm)) (noStar _ (hb.subseq hm))

end LargeKT
