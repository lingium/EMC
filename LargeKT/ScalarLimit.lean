module

public import LargeKT.Poisson

/-! Sparse-window hypotheses imply the characteristic-function approximation. -/

@[expose] public section

open Finset Filter Topology MeasureTheory

namespace LargeKT

noncomputable section

private theorem scaled_mark_error {n k t N : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hn : k*t ≤ n) (hu : n ≤ k*t+t) (hN : N+1 = k*t) (w : ℕ → ℝ) :
    let m := #(labels n N w)
    let L := (#(activeLabels N w) : ℝ) / t
    (m : ℝ) * markError n t m ≤ 12 * (L^2 / k) + 60 / (k : ℝ) + 4 * (L/t) + 8 / (t : ℝ) := by
  intro m L
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hn' : (k : ℝ)*t ≤ n := by exact_mod_cast hn
  let M := (m : ℝ) / t
  have hM : 0 ≤ M := by unfold M; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hle : M ≤ L + 2 := by
    unfold L M
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ ht']
    have he : m ≤ #(activeLabels N w) + 2 * t := by
      unfold m
      rw [labels_card (by omega)]
      omega
    rw [sub_le_iff_le_add']
    exact_mod_cast he
  have hbound : 4*M^2 + 2*M ≤ 12*L^2 + 60 := by
    nlinarith [pow_le_pow_left₀ hM hle 2, sq_nonneg (2*L-5)]
  calc
    _ ≤ (m : ℝ) * (2 * (2 * (m:ℝ) / t + 1) / ((k:ℝ)*t) + 4 / (t:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_left
        (by positivity) (mul_pos hk' ht') hn') le_rfl) (Nat.cast_nonneg _)
    _ = (4*M^2 + 2*M) / k + 4*M/t := by unfold M; field_simp; ring
    _ ≤ (12*L^2 + 60) / k + 4*(L+2)/t :=
      add_le_add (div_le_div_of_nonneg_right hbound hk'.le)
        (div_le_div_of_nonneg_right (by linarith) ht'.le)
    _ = _ := by ring

private theorem outer_correction_limit {k t n : ℕ → ℕ} {r h : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop)
    (hn : ∀ j, k j * t j ≤ n j)
    (ha : Tendsto (fun j => ((n j - k j * t j : ℕ) : ℝ) / t j)
      atTop (𝓝 (-Real.log (1 - Real.exp (-1)))))
    (hh : Tendsto h atTop (𝓝 0)) (u : ℝ) :
    Tendsto (fun j => ‖Complex.exp (outerCorrection (n j) (k j*t j-1)
      (t j) (r j) (h j) u) - 1‖) atTop (𝓝 0) := by
  let a := -Real.log (1 - Real.exp (-1))
  let rate (j : ℕ) := ((n j - (k j*t j - 1) : ℕ) : ℝ) / t j
  have h1 : Tendsto (fun j => 1 / (t j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have hrate : Tendsto rate atTop (𝓝 a) := by
    have he := ha.add h1
    rw [add_zero] at he
    apply he.congr'
    filter_upwards [hk.eventually (eventually_ge_atTop 1),
      ht.eventually (eventually_ge_atTop 1)] with j hkj htj
    have h0 := Nat.mul_pos hkj htj
    have h1 := hn j
    unfold rate
    rw [show n j - (k j*t j - 1) = n j - k j*t j + 1 by omega,
      Nat.cast_add, Nat.cast_one, add_div]
  have hz : Tendsto (fun j => ((a : ℂ) - (rate j : ℂ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (a:ℂ))).sub
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hrate)
  let f := fun j => Complex.exp (-(r j : ℂ)*u*Complex.I) - 1
  have hb (j) : ‖f j‖ ≤ 2 := by
    apply (norm_sub_le ..).trans
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have hmul : Tendsto (fun j => ((a:ℂ) - rate j) * f j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hsq : Tendsto (fun j => ‖(a : ℂ) - rate j‖ * 2) atTop (𝓝 0) :=
      by simpa using hz.norm.mul_const 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hsq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _)
  have hx : Tendsto (fun j => -(h j : ℂ) * u * Complex.I) atTop (𝓝 0) := by
    simpa using (((Complex.continuous_ofReal.continuousAt.tendsto.comp hh).neg.mul_const
      (u : ℂ)).mul_const Complex.I)
  have hfin := (Complex.continuous_exp.continuousAt.tendsto.comp (hx.add hmul)).sub_const 1
  simpa [Function.comp_def, outerCorrection, a, rate, f] using hfin.norm

/-- The actual mixture gives the required probability measures. Exposing the
active coordinates and all outside labels yields the Poisson exponent directly. -/
theorem scalar_characteristic_approximation : ScalarCharacteristicApproximation := by
  intro k t n w σ r h hk ht hn ha hw hnorm hh
  let N := fun j => k j * t j - 1
  let score := fun j E => rowScore (N j) (t j) (w j) (r j) E + h j
  refine ⟨fun j => mixture (n j) (k j) (σ j) (score j), ?_, ?_⟩
  · intro u
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let L := fun j => (#(activeLabels (N j) (w j)) : ℝ) / t j
    have h1 : Tendsto (fun j => (L j)^2 / k j) atTop (𝓝 0) := hw.1
    have h2 : Tendsto (fun j => L j / t j) atTop (𝓝 0) := hw.2
    have h3 : Tendsto (fun j => 60 / (k j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
    have h4 : Tendsto (fun j => 8 / (t j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
    have h5 := outer_correction_limit (r := r) hk ht hn ha hh u
    have hlim := ((((h1.const_mul 12).add h3).add (h2.const_mul 4)).add h4).add h5
    simp only [mul_zero, add_zero] at hlim
    have hc : -Real.log (1 - Real.exp (-1)) < 1 := by linarith [critical_constant_bounds.2]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
    filter_upwards [hk.eventually (eventually_ge_atTop 2), ht.eventually (eventually_ge_atTop 2),
      ha.eventually_lt_const hc] with j hkj htj hnj
    have hu : n j ≤ k j * t j + t j := by
      rw [div_lt_one (Nat.cast_pos.mpr (by omega : 0 < t j))] at hnj
      have hnj' : n j - k j * t j < t j := by exact_mod_cast hnj
      omega
    have he : N j + 1 = k j * t j := Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
    have hN := (Nat.sub_le (k j * t j) 1).trans (hn j)
    exact (characteristic_error (by omega : 1 ≤ k j) htj (hn j) hu hN (w j)
      (σ j) (r j) (h j) u).trans (add_le_add (scaled_mark_error hkj htj (hn j) hu he (w j)) le_rfl)
  · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j htj
    exact mixture_halfline ((Nat.le_mul_of_pos_right _ htj).trans (hn j))
      (hnorm j).gaussian_nonneg (score j)

end

end LargeKT
