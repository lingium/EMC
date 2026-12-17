module

public import LargeKT.CanonicalLaw

/-!
# Minimization over canonical models

Fix the external jump at minus one. Every closed sublevel set below the failure
probability of the zero model has bounded energy. Otherwise, renormalizing the
energy would produce a unit-energy counterexample without negative jumps.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace LargeKT.Canonical

noncomputable section

structure Minimizer where
  η : EnergyMeasure
  P : ProbabilityMeasure ℝ
  support : Supported η 1
  positive : 0 < energy η
  law : Law η 1 P
  lower : 0 < failure P
  upper : failure P ≤ Real.exp (-1)
  minimum : ∀ ν Q, Supported ν 1 → Law ν 1 Q → failure P ≤ failure Q

private theorem sublevel_bounded (hzero : ZeroEquality) {a : ℝ} (ha : a < Real.exp (-1)) :
    ∃ C : ℝ, ∀ η P, Supported η 1 → Law η 1 P → failure P ≤ a → energy η ≤ C := by
  by_contra! h
  choose η P hs hP hfail hlarge using fun j : ℕ => h (((j : ℝ) + 1)^2)
  have h1 (j : ℕ) : 1 ≤ energy (η j) :=
    le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (hlarge j).le
  choose d hd _hd' hen hbound using fun j => unit_rescale (h1 j)
  have hdiv : Tendsto (fun j => 1 / d j) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hg (j : ℕ) : (j : ℝ) ≤ d j := by
      by_contra! hc
      nlinarith [hlarge j, hbound j, hd j]
    exact tendsto_atTop_mono hg tendsto_natCast_atTop_atTop
  let ν := fun j => scaled (η j) (hd j)
  let Q := fun j => scaleLaw (P j) (d j)
  obtain ⟨ξ, φ, hφ, hξ⟩ := energy_subsequence (η := ν) (C := 1) (fun j => (hen j).le)
  have he : energy ξ = 1 := tendsto_nhds_unique (tendsto_energy hξ)
    (tendsto_const_nhds.congr (fun j => (hen (φ j)).symm))
  have hlim := hdiv.comp hφ.tendsto_atTop
  have hsup := supported_limit hξ hlim (fun j => supported_scaled (hd (φ j)) (hs (φ j)))
  have hc (u : ℝ) : Tendsto (fun j => charFun (Q (φ j) : Measure ℝ) u -
      characteristic (ν (φ j)) (1 / d (φ j)) u) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun j => (sub_eq_zero.mpr (law_scaled (hd (φ j)) (hP (φ j)) u)).symm
  obtain ⟨Q₀, hQ₀, hweak⟩ := law_limit (P := Q ∘ φ) hξ hlim hc
  have hle : failure Q₀ ≤ a := by
    apply failure_le_of_tendsto hweak
    intro x hx
    refine Eventually.of_forall fun j => ?_
    change failure (scaleLaw _ _) < _
    rw [failure_scaled _ (hd (φ j))]
    exact (hfail _).trans_lt hx
  exact ha.not_ge ((hzero ξ Q₀ hsup he hQ₀).1.trans hle)

private theorem positive_of_low_failure {η : EnergyMeasure} {P : ProbabilityMeasure ℝ}
    (h : Law η 1 P) (hlow : failure P < Real.exp (-1)) : 0 < energy η := by
  by_contra! hz
  have hm : η.mass = 0 := NNReal.coe_injective (le_antisymm hz (energy_nonneg η))
  rw [η.mass_zero_iff.mp hm] at h
  rw [law_unique h (poisson_law 1), poisson_failure] at hlow
  exact (lt_irrefl _ hlow)

def failureSet : Set ℝ := {x | ∃ η P, Supported η 1 ∧ Law η 1 P ∧ failure P = x}

theorem minimum_of_not_unit_strict (hzero : ZeroEquality) (hbad : ¬ UnitStrict) :
    Nonempty Minimizer := by
  unfold UnitStrict at hbad
  push Not at hbad
  obtain ⟨η, P, hs, hp, hP, he⟩ := hbad
  have hne : failureSet.Nonempty := ⟨failure P, η, P, hs, hP, rfl⟩
  have hlo : BddBelow failureSet := by
    refine ⟨0, ?_⟩
    rintro _ ⟨η', P', _, _, rfl⟩
    exact measureReal_nonneg
  let q := sInf failureSet
  have hinf (ν : EnergyMeasure) (Q : ProbabilityMeasure ℝ) (hν : Supported ν 1)
      (hQ : Law ν 1 Q) : q ≤ failure Q := csInf_le hlo ⟨ν, Q, hν, hQ, rfl⟩
  rcases le_total (Real.exp (-1)) q with hq | hq
  · exact ⟨⟨η, P, hs, hp, hP, failure_pos hP, he,
      fun ν Q hν hQ => he.trans (hq.trans (hinf ν Q hν hQ))⟩⟩
  rcases hq.eq_or_lt with heq | hlt
  · exact ⟨⟨η, P, hs, hp, hP, failure_pos hP, he,
      fun ν Q hν hQ => he.trans (heq.ge.trans (hinf ν Q hν hQ))⟩⟩
  obtain ⟨a, hqa, ha⟩ := exists_between hlt
  obtain ⟨C, hb⟩ := sublevel_bounded hzero ha
  obtain ⟨f, _, hlim, hf⟩ := exists_seq_tendsto_sInf hne hlo
  choose ν Q hsup hQ hval using (show ∀ j, ∃ ν Q, Supported ν 1 ∧ Law ν 1 Q ∧
    failure Q = f j from hf)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hlim.eventually_lt_const hqa)
  let τ := fun j => j + j₀
  have hτ : StrictMono τ := fun _ _ hij => Nat.add_lt_add_right hij _
  have hbound (j : ℕ) : energy (ν (τ j)) ≤ C :=
    hb _ _ (hsup (τ j)) (hQ (τ j)) ((hval _).trans_le (hj₀ _ (Nat.le_add_left ..)).le)
  obtain ⟨ξ, φ, hφ, hξ⟩ := energy_subsequence (η := ν ∘ τ) hbound
  let θ := τ ∘ φ
  have hθ := hτ.comp hφ
  have hr : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hsξ : Supported ξ 1 := supported_limit hξ hr (fun j => hsup (θ j))
  obtain ⟨R, hR, hweak⟩ := law_limit (P := Q ∘ θ) hξ hr (fun u =>
    tendsto_const_nhds.congr (fun j => (sub_eq_zero.mpr (hQ (θ j) u)).symm))
  have hh : failure R ≤ q := by
    apply failure_le_of_tendsto hweak
    intro x hx
    filter_upwards [(hlim.comp hθ.tendsto_atTop).eventually_lt_const hx] with j hj
    exact (hval (θ j)).trans_lt hj
  exact ⟨⟨ξ, R, hsξ, positive_of_low_failure hR (hh.trans_lt hlt), hR, failure_pos hR,
    hh.trans hq, fun ν' Q' hν' hQ' => hh.trans (hinf ν' Q' hν' hQ')⟩⟩

end

end LargeKT.Canonical

