module

public import LargeKT.StarParameters
public import LargeKT.Slack

/-! Near-star exclusion from homogeneous dense completion, using the old last
head to bound the point degrees after each deletion. -/

@[expose] public section

open Filter Topology Finset

namespace LargeKT

theorem no_near_star_of_dense_completion (h : DenseCompletion)
    (b : ℕ → CriticalExample) (hb : ResidualSequence b) :
    ¬ Tendsto (fun j => (b j).tailDensity) atTop (𝓝 0) := by
  intro hβ
  obtain ⟨η, K, hη, hslack⟩ := slack_of_dense_completion h
  let C := 2 / η + 1
  let R := 30003 * C
  let ε := 1 / (4 * R)
  let δ := min (1 / 10000) ((ε^2 / 16)^3 / 576)
  let H := 4 / δ + 2 / η
  have hC : 0 < C := by unfold C; positivity
  have hR : 0 < R := by unfold R; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/10000 := min_le_left ..
  have he : 288 * (δ + δ^2) ≤ (ε^2 / 16)^3 := by
    have hle : δ ≤ (ε^2 / 16)^3 / 576 := min_le_right ..
    nlinarith
  have her : R * ε ≤ 1 / 4 := by unfold ε; apply le_of_eq; field_simp
  have hh : 4 ≤ H * δ := by
    unfold H
    rw [add_mul, div_mul_cancel₀ _ hδ.ne']
    exact le_add_of_nonneg_right (by positivity)
  have hhη : 2 ≤ H * η := by
    unfold H
    rw [add_mul, div_mul_cancel₀ _ hη.ne']
    exact le_add_of_nonneg_left (by positivity)
  let p := fun j => 3 * C * ((b j).tailDensity + 1 / (b j).t)
  have ht : Tendsto (fun j => ((b j).t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hb.escapes.2
  have hinv : Tendsto (fun j => 1 / ((b j).t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa [p] using (hβ.add hinv).const_mul (3 * C)
  have hsm : Tendsto (fun j => 5000 * (H * p j)^2 + p j * (21/20)) atTop (𝓝 0) := by
    simpa using (((hp.const_mul H).pow 2).const_mul 5000).add (hp.mul_const (21/20))
  have hl : Tendsto (fun j => 8 * H^2 * p j * R) atTop (𝓝 0) := by
    simpa using (hp.const_mul (8 * H^2)).mul_const R
  have hhalf : Tendsto (fun j => (b j).t / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [hb.escapes.2.eventually (eventually_ge_atTop (2*m))] with j hj
    omega
  have hhalf' : Tendsto (fun j => (((b j).t / 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hhalf
  have hd : Tendsto (fun j => 1 / (((b j).t / 2 : ℕ) : ℝ)^2) atTop (𝓝 0) :=
    by
      have hi : Tendsto (fun j => 1 / (((b j).t / 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hhalf'
      simpa [div_pow] using hi.pow 2
  have h2 : Tendsto (fun j => 2 * (b j).tailDensity) atTop (𝓝 0) := by
    simpa using hβ.const_mul 2
  suffices ∀ᶠ _j : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [hb.escapes.1.eventually (eventually_ge_atTop (max 8 K)),
    hb.escapes.2.eventually (eventually_ge_atTop (2*K)),
    hd.eventually_lt_const (by positivity : 0 < ε^2 / 16),
    hp.eventually_lt_const (by norm_num : (0 : ℝ) < 1/10),
    hsm.eventually_lt_const (by positivity : 0 < δ/4),
    hl.eventually_lt_const zero_lt_one, h2.eventually_lt_const hδ] with j hk htj hdj hpj hsmj hlj hbj
  exact star_parameter_exclusion (hb j).2.2 ((le_max_left ..).trans hk) ((le_max_right ..).trans hk)
    htj hslack hη rfl hδ hδ' hε he hdj.le rfl her hh hhη rfl hpj.le hsmj.le hlj.le hbj.le

/-- After the two endpoint reductions, the inputs still required are stated explicitly. -/
theorem existence_of_dense_completion_and_dichotomy (hd : DenseCompletion)
    (dichotomy : ∀ b, ResidualSequence b → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (fun j => (b (φ j)).cliqueDefect) atTop (𝓝 0) ∨
       Tendsto (fun j => (b (φ j)).tailDensity) atTop (𝓝 0))) :
    LargeParameterEMC :=
  existence_of_endpoint_results dichotomy (no_near_clique_of_dense_completion hd)
    (no_near_star_of_dense_completion hd)

end LargeKT
