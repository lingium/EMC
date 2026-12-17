module

public import LargeKT.BarrierScalar

/-!
# Excluding strict contact minimizers

The conditional moments and window lower bounds at zero penalty (`C = v`) give a
bounded comparison function. Integration by parts for the actual Laplace transform
then rules out contact models with failure probability at most `exp (-1)`.
-/

@[expose] public section

open Real Set MeasureTheory

namespace LargeKT

noncomputable section

namespace Barrier

def intensity := -Real.log (1 - Real.exp (-1))

theorem exp_one_bounds : (2.718 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2.7184 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

theorem intensity_bounds : 0.458 ≤ intensity ∧ intensity ≤ 0.459 := by
  have h1 := abs_le.mp (Real.exp_bound (x := -1) (n := 8) (by norm_num) (by decide))
  have h2 := abs_le.mp (Real.exp_bound (x := -0.458) (n := 7) (by norm_num) (by decide))
  have h3 := abs_le.mp (Real.exp_bound (x := -0.459) (n := 7) (by norm_num) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 h3
  have hp : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  unfold intensity
  constructor
  · suffices Real.log (1 - Real.exp (-1)) < -0.458 by linarith
    rw [Real.log_lt_iff_lt_exp hp]
    linarith
  · suffices -0.459 < Real.log (1 - Real.exp (-1)) by linarith
    rw [Real.lt_log_iff_exp_lt hp]
    linarith

theorem intensity_pos : 0 < intensity := by linarith [intensity_bounds.1]

private theorem intensity_cost : intensity * (Real.exp 1 - 2) ≤ 0.330 := by
  have he := exp_one_bounds
  have ha := intensity_bounds
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr he.2)]

private theorem intensity_slope : 1.24 ≤ intensity * Real.exp 1 := by
  have he := exp_one_bounds
  have ha := intensity_bounds
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr he.1)]

variable {v b ρ w Λ : ℝ}

/-- For small variance, use a comparison function affine in `exp(-s)`. -/
private theorem low_profile (hΛ : Real.exp 1 - 1 ≤ Λ) (hr : 0 < ρ)
    (hv : 0 < v) (hsmall : v ≤ 0.68) (hrv : ρ ≤ 0.625 * Real.sqrt v)
    (hb : 0 ≤ b) (hbv : b ≤ v) (hc : 0.5 * Real.sqrt v ≤ intensity * (Λ-w)) :
    ∃ (B d : ℝ → ℝ) (M : ℝ), B 0 = Λ ∧
      (∀ s, 0 ≤ s → HasDerivAt B (d s) s) ∧ (∀ s, 0 ≤ s → |B s| ≤ M) ∧
      (∀ s, 0 ≤ s → ρ ≤ B s) ∧
      (∀ s, 0 ≤ s → contactSource v b intensity ρ w s < contactSlope v b intensity ρ s * B s - d s) := by
  let B := fun s => Λ - v * (1 - Real.exp (-s))
  let d := fun s => -v * Real.exp (-s)
  have hroot : Real.sqrt v ≤ 0.825 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hρ : ρ ≤ 0.516 := by linarith
  have hgap : v < Λ - w := by
    apply lt_of_mul_lt_mul_left _ intensity_pos.le
    have hvs : v ≤ Real.sqrt v := by
      nlinarith [Real.sq_sqrt hv.le, Real.sqrt_nonneg v]
    linarith [mul_le_mul_of_nonneg_right intensity_bounds.2 hv.le]
  have hbounds (s : ℝ) (hs : 0 ≤ s) :
      1 ≤ B s ∧ (1 + Real.exp (-s)) / 2 ≤ B s - ρ ∧ w < B s ∧ B s ≤ Λ := by
    have hx := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    have h0 := Real.exp_pos (-s)
    have h1 := mul_nonneg hv.le h0.le
    have h2 := mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr hx)
    have h3 := mul_nonneg hv.le (sub_nonneg.mpr hx)
    have he := exp_one_bounds.1
    unfold B
    constructor
    · linarith
    constructor
    · linarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨B, d, Λ, by simp [B], ?_, ?_, ?_, ?_⟩
  · intro s _
    have h := ((((hasDerivAt_id' s).neg.exp).const_sub 1).const_mul v).const_sub Λ
    unfold B d
    convert h using 1
    ring!
  · intro s hs
    have h := hbounds s hs
    rw [abs_of_nonneg (zero_le_one.trans h.1)]
    exact h.2.2.2
  · intro s hs
    exact le_trans (by linarith : ρ ≤ 1) (hbounds s hs).1
  · intro s hs
    obtain ⟨h1, h2, h3, _⟩ := hbounds s hs
    have hx := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    have hpos := mul_pos (mul_pos (mul_pos intensity_pos hr) (Real.exp_pos (ρ*s))) (sub_pos.mpr h3)
    have hf : 0 ≤ (B s - ρ)*s - (1-Real.exp (-s)) := by
      have hJ := unitDeficit_nonneg hs
      unfold unitDeficit at hJ
      linarith [mul_le_mul_of_nonneg_right h2 hs]
    have hfirst := mul_nonneg (mul_nonneg (sub_nonneg.mpr hbv) (sub_nonneg.mpr h1))
      (sub_nonneg.mpr hx)
    unfold contactSource contactSlope d
    linarith only [hfirst, mul_nonneg hb hf, hpos]


/-- For larger variance, compare with the bounded solution for the unit Poisson model. -/
private theorem high_profile {u : ℝ} (hΛ : Real.exp 1 - 1 ≤ Λ) (hr : 0 < ρ)
    (hv : 0.68 ≤ v) (hv' : v ≤ 1.17) (hrv : ρ ≤ 0.625 * Real.sqrt v)
    (hb : 0 ≤ b) (hbv : b ≤ v) (hc : 0.5 * Real.sqrt v ≤ intensity * (Λ-w))
    (hvu : v = 1 + ρ*u) (hu : u ≤ 0.542 - 0.458*ρ)
    (hcu : 0.24 ≤ intensity * (Λ-w) - u) :
    ∃ (B d : ℝ → ℝ) (M : ℝ), B 0 = Λ ∧
      (∀ s, 0 ≤ s → HasDerivAt B (d s) s) ∧ (∀ s, 0 ≤ s → |B s| ≤ M) ∧
      (∀ s, 0 ≤ s → ρ ≤ B s) ∧
      (∀ s, 0 ≤ s → contactSource v b intensity ρ w s < contactSlope v b intensity ρ s * B s - d s) := by
  let B := fun s => profile s + (Λ - (Real.exp 1 - 1))
  have h1 (s : ℝ) : 1 ≤ B s := by unfold B; linarith [profile_one s]
  have hρ : ρ ≤ 1 := by
    have hs : Real.sqrt v ≤ 1.1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith
  refine ⟨B, fun s => -decay s, Λ + 1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold B
    rw [profile_zero]
    ring
  · exact fun s _ => (profile_deriv s).add_const _
  · intro s hs
    rw [abs_of_nonneg (zero_le_one.trans (h1 s))]
    unfold B
    linarith [profile_upper hs]
  · exact fun s _ => hρ.trans (h1 s)
  · intro s hs
    have hmain := scalar_comparison hs hr hrv hv hv' hb hbv hvu hu
      intensity_bounds.1 intensity_cost hc hcu
    have hE : 0 ≤ unitExponent s := by unfold unitExponent; linarith [Real.add_one_le_exp (-s)]
    have hx := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    have hbase := mul_nonneg (sub_nonneg.mpr hΛ) (add_nonneg
      (mul_nonneg (by linarith : 0 ≤ v) (sub_nonneg.mpr hx)) (mul_nonneg hb hE))
    have hid : contactSlope v b intensity ρ s * B s - (-decay s) - contactSource v b intensity ρ w s =
        ρ * margin intensity (intensity * (Λ-w)) ρ u s +
        b * (profile s * unitExponent s - ρ*s) +
        (Λ - (Real.exp 1 - 1)) * (v * (1 - Real.exp (-s)) + b * unitExponent s) := by
      unfold contactSlope contactSource B margin unitExponent
      rw [decay_identity, hvu]
      ring
    exact sub_pos.mp (hid.symm ▸ add_pos_of_pos_of_nonneg hmain hbase)

/-- The moment bounds on the positive and negative sides determine the range of contact
parameters. -/
theorem exists_barrier (hΛ : Real.exp 1 - 1 ≤ Λ) (hr : 0 < ρ) (hv : 0 < v)
    (hrv : ρ ≤ 0.625 * Real.sqrt v) (hb : 0 ≤ b) (hbv : b ≤ v)
    (hw : ρ ≤ w) (hm : v + intensity*ρ*(1+w) ≤ 1 + ρ)
    (hc : 0.5 * Real.sqrt v ≤ intensity * (Λ-w)) :
    ∃ (B d : ℝ → ℝ) (M : ℝ), B 0 = Λ ∧
      (∀ s, 0 ≤ s → HasDerivAt B (d s) s) ∧ (∀ s, 0 ≤ s → |B s| ≤ M) ∧
      (∀ s, 0 ≤ s → ρ ≤ B s) ∧
      (∀ s, 0 ≤ s → contactSource v b intensity ρ w s < contactSlope v b intensity ρ s * B s - d s) := by
  rcases le_total v 0.68 with hlow | hhigh
  · exact low_profile hΛ hr hv hlow hrv hb hbv hc
  let u := (v-1)/ρ
  have hvu : v = 1 + ρ*u := by unfold u; rw [mul_div_cancel₀ _ hr.ne']; ring
  have hu0 : u ≤ 1 - intensity * (1 + w) := by
    unfold u
    rw [div_le_iff₀ hr]
    linarith
  have hu : u ≤ 0.542 - 0.458 * ρ := by
    have h := mul_le_mul intensity_bounds.1 (add_le_add_right hw 1) (by positivity) intensity_pos.le
    linarith
  have hcu : 0.24 ≤ intensity * (Λ-w) - u := by
    linarith only [intensity_slope, hu0, mul_le_mul_of_nonneg_left hΛ intensity_pos.le]
  have hv' : v ≤ 1.17 := by
    rw [hvu]
    nlinarith [mul_le_mul_of_nonneg_left hu hr.le, sq_nonneg (ρ - 0.592)]
  exact high_profile hΛ hr hhigh hv' hrv hb hbv hc hvu hu hcu


def positiveMean (ρ v : ℝ) := (ρ + Real.sqrt (ρ ^ 2 + 4 * v)) / 2

/-- An algebraic consequence of the conditional mean bound `ρ/a ≤ L`. -/
theorem scale_bound (hr : 0 < ρ) (hv : 0 < v)
    (hL : ρ / intensity ≤ positiveMean ρ v) :
    ρ ≤ 0.625 * Real.sqrt v := by
  have h1 : 2.178 * ρ ≤ positiveMean ρ v := by
    refine le_trans ((le_div_iff₀ intensity_pos).mpr ?_) hL
    linarith [mul_le_mul_of_nonneg_left intensity_bounds.2 hr.le]
  have h2 : positiveMean ρ v * (positiveMean ρ v - ρ) = v := by
    unfold positiveMean
    linarith only [Real.sq_sqrt (by positivity : 0 ≤ ρ^2 + 4*v)]
  have h3 := mul_le_mul h1 (sub_le_sub h1 (le_refl ρ))
    (by linarith : 0 ≤ 2.178*ρ-ρ) (by linarith)
  rw [h2] at h3
  apply (pow_le_pow_iff_left₀ hr.le (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow, Real.sq_sqrt hv.le]
  nlinarith

/-- The probability loss estimate gives a uniform strict margin at zero penalty. -/
theorem positive_loss_bound {c : ℝ} (hr : 0 < ρ) (hv : 0 < v)
    (hrv : ρ ≤ 0.625 * Real.sqrt v)
    (hcost : (1 - Real.exp (-1)) * v / (positiveMean ρ v - 0.168 * ρ) ≤ c) :
    0.5 * Real.sqrt v ≤ c := by
  have hp : 0 < positiveMean ρ v - 0.168 * ρ := by
    unfold positiveMean
    linarith [Real.sqrt_nonneg (ρ ^ 2 + 4*v)]
  have hx : 0.63 ≤ 1 - Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2.718) exp_one_bounds.1
    linarith
  have hsqrt := Real.sqrt_pos_of_pos hv
  have hroot : Real.sqrt (ρ ^ 2 + 4*v) ≤ 2.1 * Real.sqrt v := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hv.le]
    have h := pow_le_pow_left₀ hr.le hrv 2
    rw [mul_pow, Real.sq_sqrt hv.le] at h
    exact ⟨by positivity, by linarith⟩
  have hden : positiveMean ρ v - 0.168*ρ ≤ 1.258 * Real.sqrt v := by
    unfold positiveMean
    linarith
  refine le_trans ((le_div_iff₀ hp).mpr ?_) hcost
  linarith only [mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 0.5 * Real.sqrt v),
    mul_le_mul_of_nonneg_right hx hv.le, Real.sq_sqrt hv.le, hv]

theorem contact_mean_bound (hr : 0 < ρ) (hv : 0 < v) (hbv : b ≤ v) (hw : ρ ≤ w)
    (hsecond : (v + intensity*ρ*(1+w))^2 ≤ v + ρ*b +
      intensity*ρ*(v + intensity*ρ*(1+w)) + intensity*ρ^2*(1+w)) :
    v + intensity*ρ*(1+w) ≤ 1 + ρ := by
  let m := v + intensity*ρ*(1+w)
  have hm : 0 < m - intensity*ρ := by
    unfold m
    linarith only [hv, mul_pos (mul_pos intensity_pos hr) (hr.trans_le hw)]
  change m ≤ 1 + ρ
  apply (mul_le_mul_iff_left₀ hm).mp
  unfold m
  linarith only [hsecond, mul_le_mul_of_nonneg_left hbv hr.le,
    mul_le_mul_of_nonneg_left hw (mul_pos intensity_pos hr).le]

end Barrier

open Barrier

/-- A strict lower bound on the failure probability of a contact model. The inputs are the
variance measure, two exponential bounds from integration by parts, the second moment
estimate, the positive conditional mean comparison and the loss estimate on the positive
half-line. The proof constructs the comparison function and derives the numerical
bounds. -/
theorem strict_contact_of_window_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K T k t P : ℝ → ℝ} {v b ρ w F : ℝ}
    (hF : 0 < F) (hr : 0 < ρ) (hv : 0 < v)
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) ρ)
    (hpos : μ.real univ = v - b) (hneg : ν.real univ = b)
    (hP : Measurable P) (hp : ∀ᵐ z ∂ν, 0 ≤ P z ∧ P z ≤ z)
    (hw : ρ ≤ w)
    (hK0 : K 0 = 0) (hT0 : T 0 = 1)
    (hK : ∀ s, 0 ≤ s → HasDerivAt K (k s) s) (hT : ∀ s, 0 ≤ s → HasDerivAt T (t s) s)
    (hrest : ∀ s, 0 ≤ s → |Real.exp (K s) - F * T s| ≤ 1)
    (hk : ∀ s, 0 ≤ s → k s = (∫ u, jumpSlope u s ∂μ) + (∫ z, jumpSlope (-z) s ∂ν) +
      intensity * ρ * Real.exp (ρ * s))
    (ht : ∀ s, 0 ≤ s → t s - k s * T s ≤ v +
      (∫ z, P z * jumpSlope (-z) s ∂ν) + intensity * ρ * w * Real.exp (ρ * s))
    (hsecond : (v + intensity*ρ*(1+w))^2 ≤ v + ρ*b +
      intensity*ρ*(v + intensity*ρ*(1+w)) + intensity*ρ^2*(1+w))
    (hL : F ≤ Real.exp (-1) → ρ / intensity ≤ positiveMean ρ v)
    (hcost : F ≤ Real.exp (-1) → ρ ≤ 0.64 * Real.sqrt v →
      (1 - Real.exp (-1)) * v / (positiveMean ρ v - 0.168 * ρ) ≤ intensity * ((1-F)/F-w)) :
    Real.exp (-1) < F := by
  by_contra! hfail
  have hb : 0 ≤ b := measureReal_nonneg.trans_eq hneg
  have hbv : b ≤ v := sub_nonneg.mp (measureReal_nonneg.trans_eq hpos)
  have hm := contact_mean_bound hr hv hbv hw hsecond
  have hrv := scale_bound hr hv (hL hfail)
  have hc := positive_loss_bound hr hv hrv (hcost hfail (by linarith [Real.sqrt_nonneg v]))
  have hΛ : Real.exp 1 - 1 ≤ (1 - F) / F := by
    have hh := one_div_le_one_div_of_le hF hfail
    rw [Real.exp_neg, one_div, inv_inv] at hh
    rw [sub_div, div_self hF.ne']
    exact sub_le_sub hh le_rfl
  exact no_contact_barrier_of_windows hF intensity_pos hr hμ hν hpos hneg hP hp le_rfl hK0
    hT0 hK hT hrest hk ht (exists_barrier hΛ hr hv hrv hb hbv hw hm hc)

end

end LargeKT

