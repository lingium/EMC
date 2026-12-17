module

public import Common.Reduction
public import LargeKT.CriticalLimit

/-! The sequence argument of the main text, including the uniformity of K. -/

@[expose] public section

open Finset Filter Topology

namespace LargeKT

/-- A shifted row exceeding the bound at one of the two adjacent crossing sizes. -/
structure CriticalExample where
  k : ℕ
  t : ℕ
  n : ℕ
  c : ℕ
  F : Family
  hk : 2 ≤ k
  ht : 2 ≤ t
  hn : k * t ≤ n
  cross : Crossing k t c
  side : n = c - 1 ∨ n = c
  uniform : F ⊆ slice n k
  shifted : Shifted F
  excess : bound n k t < #F

namespace CriticalExample

/-- These hypotheses belong to the uncolored problem only. -/
structure Ordinary (b : CriticalExample) : Prop where
  free : ¬ HasMatching b.F b.t
  maximal : Saturated b.F b.n b.k b.t

theorem rooted (b : CriticalExample) (ho : b.Ordinary) {E : Edge} (he : E ∈ b.F) :
    FullRoot b.F b.n b.k (E ∩ range (b.k * b.t - 1)) :=
  complete_root b.uniform b.shifted ho.maximal ho.free he

theorem overflow (b : CriticalExample) (ho : b.Ordinary) (A : Fin b.t → Edge) (hA : ∀ i, A i ∈ b.F) :
    ∃ x ≤ b.k * b.t - 1, x < ∑ i, #(A i ∩ range x) := by
  by_contra! h
  exact ho.free (prefix_allocation_core b.uniform b.shifted A hA h)

def inWindow (b : CriticalExample) : Prop :=
  45 * b.t ≤ 100 * (b.n - b.k * b.t) ∧ 100 * (b.n - b.k * b.t) ≤ 47 * b.t

noncomputable def cliqueDefect (b : CriticalExample) : ℝ :=
  (#(slice (b.k * b.t - 1) b.k \ b.F) : ℝ) / clique b.k b.t

noncomputable def tailDensity (b : CriticalExample) : ℝ :=
  (#(((range b.n \ range b.t).powersetCard b.k) ∩ b.F) : ℝ) / (b.n - b.t).choose b.k

end CriticalExample

private theorem critical_example_of_failure {k t n : ℕ}
    (hk : 2 ≤ k) (ht : 2 ≤ t) (h : ¬ EMC n k t) :
    ∃ b : CriticalExample, b.k = k ∧ b.t = t ∧ b.Ordinary := by
  obtain ⟨c, hc⟩ := crossing_exists hk ht
  have hbad : ∃ m, (m = c - 1 ∨ m = c) ∧ ¬ EMC m k t := by
    by_contra! he
    exact h (two_critical_sizes hk ht hc (he _ (.inl rfl)) (he _ (.inr rfl)) n)
  obtain ⟨m, hside, hm⟩ := hbad
  have hm' : k * t ≤ m := le_of_not_gt fun h' => hm (emc_small (by omega))
  unfold EMC at hm
  push Not at hm
  obtain ⟨F, hf, hfree, hsize⟩ := hm
  obtain ⟨G, hg, hgt, hfg, hs, hsat⟩ := shifted_saturated_extension hf hfree
  exact ⟨⟨k, t, m, c, G, hk, ht, hm', hc, hside, hg, hs,
    hsize.trans_le hfg⟩, rfl, rfl, hgt, hsat⟩

/-- The two growth rates are independent. -/
def Escapes (b : ℕ → CriticalExample) : Prop :=
  Tendsto (fun j => (b j).k) atTop atTop ∧ Tendsto (fun j => (b j).t) atTop atTop

theorem critical_limits {b : ℕ → CriticalExample} (hb : Escapes b) :
    Tendsto (fun j => (((b j).n - (b j).k * (b j).t : ℕ) : ℝ) / (b j).t)
      atTop (𝓝 (-Real.log (1 - Real.exp (-1)))) ∧
    Tendsto (fun j => (clique (b j).k (b j).t : ℝ) / (b j).n.choose (b j).k)
      atTop (𝓝 (1 - Real.exp (-1))) ∧
    Tendsto (fun j => (star (b j).n (b j).k (b j).t : ℝ) / (b j).n.choose (b j).k)
      atTop (𝓝 (1 - Real.exp (-1))) := by
  apply tendsto_critical_limits (nc := fun j => (b j).c) (n := fun j => (b j).n) hb.1 hb.2
  refine Eventually.of_forall fun j => ?_
  have h := (b j).side
  exact ⟨(b j).hn, by omega, by omega, (b j).cross.before, (b j).cross.after⟩

theorem Escapes.window {b : ℕ → CriticalExample} (hb : Escapes b) :
    ∀ᶠ j in atTop, (b j).inWindow :=
  eventually_critical_window hb.2 (critical_limits hb).1

/-- Failure at unbounded independent parameters produces actual shifted, maximal
families, even if the required rate of growth is prescribed in advance. -/
theorem examples_of_failure (h : ¬ LargeParameterEMC) (rate : ℕ → ℕ) :
    ∃ b : ℕ → CriticalExample, Escapes b ∧ (∀ j, (b j).Ordinary) ∧
      ∀ j, rate j ≤ (b j).k ∧ rate j ≤ (b j).t := by
  unfold LargeParameterEMC at h
  push Not at h
  have ex : ∀ j, ∃ b : CriticalExample, max j (rate j) ≤ b.k ∧ max j (rate j) ≤ b.t ∧ b.Ordinary := by
    intro j
    obtain ⟨k, t, n, hk, ht, _, hbad⟩ := h (max 2 (max j (rate j))) (le_max_left ..)
    obtain ⟨b, rfl, rfl, ho⟩ := critical_example_of_failure (by omega) (by omega) hbad
    exact ⟨b, by omega, by omega, ho⟩
  choose b hb using ex
  refine ⟨b, ⟨tendsto_atTop_mono (fun j => (le_max_left ..).trans (hb j).1) tendsto_id,
    tendsto_atTop_mono (fun j => (le_max_left ..).trans (hb j).2.1) tendsto_id⟩, fun j => (hb j).2.2, ?_⟩
  exact fun j => ⟨(le_max_right ..).trans (hb j).1, (le_max_right ..).trans (hb j).2.1⟩

/-- Exact equivalence to excluding a fast-growing sequence entirely in the window. -/
theorem largeParameterEMC_iff_no_window_sequence :
    LargeParameterEMC ↔ ¬ ∃ b : ℕ → CriticalExample,
      ∀ j, j ^ 200 ≤ (b j).k ∧ j ^ 200 ≤ (b j).t ∧ (b j).inWindow ∧ (b j).Ordinary := by
  constructor
  · rintro ⟨K, _, h⟩ ⟨b, hb⟩
    have hK := Nat.le_self_pow (by decide : 200 ≠ 0) K
    exact (b K).excess.not_ge (h _ _ _ (hK.trans (hb K).1) (hK.trans (hb K).2.1)
      (b K).hn _ (b K).uniform (hb K).2.2.2.free)
  · intro h
    by_contra hf
    obtain ⟨b, he, ho, hb⟩ := examples_of_failure hf (fun j => j ^ 200)
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp he.window
    apply h
    refine ⟨fun j => b (j + j₀), fun j => ?_⟩
    have hp := Nat.pow_le_pow_left (Nat.le_add_right j j₀) 200
    exact ⟨hp.trans (hb _).1, hp.trans (hb _).2, hj₀ _ (Nat.le_add_left ..), ho _⟩

end LargeKT
