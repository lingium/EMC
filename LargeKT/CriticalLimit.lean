module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic location of the two critical sizes

Let `k` and `t` tend to infinity independently. Bound the logarithm of a binomial
coefficient ratio from both sides. Limits at the comparison points
`k * t + ⌊c * t⌋₊` then locate the two critical sizes.
-/

@[expose] public section

open Filter Topology Finset

namespace LargeKT

/-- A finite product representation of a ratio of binomial coefficients. -/
theorem choose_ratio_prod (m n k : ℕ) :
    (m.choose k : ℝ) / n.choose k = ∏ i ∈ range k, ((m - i : ℕ) : ℝ) / (↑(n - i : ℕ) : ℝ) := by
  have hk : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hk]

/-- Apply `1 - x⁻¹ ≤ log x ≤ x - 1` to each factor, retaining the denominators on both
sides. -/
theorem log_choose_ratio_bounds {m n k : ℕ} (hm : k < m) (hn : m ≤ n) :
    -(k * ((n : ℝ) - m) / (m - k)) ≤ Real.log ((m.choose k : ℝ) / n.choose k) ∧
    Real.log ((m.choose k : ℝ) / n.choose k) ≤ -(k * ((n : ℝ) - m) / n) := by
  have hmk : (k : ℝ) < m := by exact_mod_cast hm
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ i ∈ range k, 0 < (↑(m - i : ℕ) : ℝ) / (↑(n - i : ℕ) : ℝ) := by
    intro i hi
    have hik := mem_range.mp hi
    exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [choose_ratio_prod, Real.log_prod (fun i hi => (hpos i hi).ne')]
  have hterm : ∀ i ∈ range k,
      -(((n : ℝ) - m) / (m - k)) ≤ Real.log ((↑(m - i : ℕ) : ℝ) / (↑(n - i : ℕ) : ℝ)) ∧
      Real.log ((↑(m - i : ℕ) : ℝ) / (↑(n - i : ℕ) : ℝ)) ≤ -(((n : ℝ) - m) / n) := by
    intro i hi
    have hik := mem_range.mp hi
    have hik' : (i : ℝ) < k := by exact_mod_cast hik
    have hmi : (0 : ℝ) < m - (i : ℝ) := by linarith
    have hni : (0 : ℝ) < n - (i : ℝ) := by linarith
    constructor
    · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (hpos i hi))
      rw [Nat.cast_sub (show i ≤ m by omega), Nat.cast_sub (show i ≤ n by omega), inv_div]
      calc
        _ ≤ -(((n : ℝ) - m) / (m - i)) :=
          neg_le_neg (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))
        _ = _ := by field_simp; ring
    · refine le_trans (Real.log_le_sub_one_of_pos (hpos i hi)) ?_
      rw [Nat.cast_sub (show i ≤ m by omega), Nat.cast_sub (show i ≤ n by omega)]
      calc
        _ = -(((n : ℝ) - m) / (n - i)) := by field_simp; ring
        _ ≤ _ := neg_le_neg (div_le_div_of_nonneg_left (by linarith) hni (by simp))
  constructor
  · simpa only [sum_const, card_range, nsmul_eq_mul, mul_neg, ← mul_div_assoc]
      using sum_le_sum (s := range k) (fun i hi => (hterm i hi).1)
  · simpa only [sum_const, card_range, nsmul_eq_mul, mul_neg, ← mul_div_assoc]
      using sum_le_sum (s := range k) (fun i hi => (hterm i hi).2)

variable {k t m n : ℕ → ℕ} {c : ℝ}

/-- Cancel the common scale `kt` to identify the shared limit of the two logarithmic bounds. -/
private theorem tendsto_exponent {d b : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun j => d j / t j) atTop (𝓝 c))
    (hb : Tendsto (fun j => b j / (k j * (t j : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun j => -((k j : ℝ) * d j / b j)) atTop (𝓝 (-c)) := by
  have hv := (hd.div hb one_ne_zero).neg
  rw [div_one] at hv
  refine hv.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
  have htj : (t j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  dsimp
  rw [div_div_div_comm, mul_comm (k j : ℝ), div_mul_eq_div_div, div_self htj,
    one_div, div_inv_eq_mul]
  ring

/-- If `n/(kt) → 1` and the number of deleted vertices satisfies `(n-m)/t → c`, the
hypergeometric probability of avoiding every deleted vertex tends to `exp (-c)`. -/
theorem tendsto_choose_ratio
    (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop)
    (hn : Tendsto (fun j => (n j : ℝ) / (k j * (t j : ℝ))) atTop (𝓝 1))
    (hd : Tendsto (fun j => ((n j : ℝ) - m j) / t j) atTop (𝓝 c))
    (hmn : ∀ᶠ j in atTop, m j ≤ n j) :
    Tendsto (fun j => ((m j).choose (k j) : ℝ) / (n j).choose (k j)) atTop
      (𝓝 (Real.exp (-c))) := by
  have hki := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have hti := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht
  have hb : Tendsto (fun j => ((m j : ℝ) - k j) / (k j * (t j : ℝ))) atTop (𝓝 1) := by
    have hv := (hn.sub (hd.mul hki)).sub hti
    simp only [mul_zero, sub_zero] at hv
    refine hv.congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0), ht.eventually (eventually_gt_atTop 0)]
        with j hkj htj
    have hK : (k j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hkj).ne'
    have hT : (t j : ℝ) ≠ 0 := (Nat.cast_pos.mpr htj).ne'
    simp only [Function.comp_apply]
    field_simp
    ring
  have hm : ∀ᶠ j in atTop, k j < m j := by
    filter_upwards [hb.eventually_const_lt zero_lt_one] with j hj
    have hp : (0 : ℝ) < (m j : ℝ) - k j := by
      by_contra! h
      exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h (by positivity))) hj
    exact_mod_cast sub_pos.mp hp
  have hlog : Tendsto (fun j => Real.log (((m j).choose (k j) : ℝ) / (n j).choose (k j)))
      atTop (𝓝 (-c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_exponent ht hd hb) (tendsto_exponent ht hd hn) ?_ ?_
    · filter_upwards [hm, hmn] with j hj hj' using (log_choose_ratio_bounds hj hj').1
    · filter_upwards [hm, hmn] with j hj hj' using (log_choose_ratio_bounds hj hj').2
  refine hlog.rexp.congr' ?_
  filter_upwards [hm, hmn] with j hj hj'
  exact Real.exp_log (div_pos (Nat.cast_pos.mpr (Nat.choose_pos hj.le))
    (Nat.cast_pos.mpr (Nat.choose_pos (hj.le.trans hj'))))


/-- The limiting densities of the clique and the star at any fixed limiting location. -/
theorem tendsto_candidate_ratios
    (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop)
    (hkn : ∀ᶠ j in atTop, k j * t j ≤ n j)
    (hc : Tendsto (fun j => ((n j - k j * t j : ℕ) : ℝ) / t j) atTop (𝓝 c)) :
    Tendsto (fun j => ((k j * t j - 1).choose (k j) : ℝ) / (n j).choose (k j))
      atTop (𝓝 (Real.exp (-c))) ∧
    Tendsto (fun j => (↑((n j).choose (k j) - (n j - (t j - 1)).choose (k j) : ℕ) : ℝ) /
      (n j).choose (k j)) atTop (𝓝 (1 - Real.exp (-1))) := by
  have hki := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have hti := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht
  have hlarge : ∀ᶠ j in atTop, 1 ≤ k j ∧ 1 ≤ t j ∧ k j * t j ≤ n j :=
    (hk.eventually (eventually_ge_atTop 1)).and ((ht.eventually (eventually_ge_atTop 1)).and hkn)
  have hn : Tendsto (fun j => (n j : ℝ) / (k j * (t j : ℝ))) atTop (𝓝 1) := by
    have hv := (hc.mul hki).add (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [mul_zero, zero_add] at hv
    refine hv.congr' ?_
    filter_upwards [hlarge] with j hj
    obtain ⟨hkj, htj, hnj⟩ := hj
    have hK : (k j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hkj).ne'
    have hT : (t j : ℝ) ≠ 0 := (Nat.cast_pos.mpr htj).ne'
    simp only [Function.comp_apply, Nat.cast_sub hnj, Nat.cast_mul]
    field_simp
    ring
  constructor
  · refine tendsto_choose_ratio hk ht hn ?_ ?_
    · have hv := hc.add hti
      rw [add_zero] at hv
      refine hv.congr' ?_
      filter_upwards [hlarge] with j hj
      obtain ⟨hkj, htj, hnj⟩ := hj
      have hkt : 1 ≤ k j * t j := Nat.mul_pos hkj htj
      simp only [Function.comp_apply, Nat.cast_sub hnj, Nat.cast_sub hkt, Nat.cast_one]
      ring
    · filter_upwards [hkn] with j hj using (Nat.sub_le _ _).trans hj
  · have hd : Tendsto (fun j => ((n j : ℝ) - ↑(n j - (t j - 1) : ℕ)) / t j) atTop (𝓝 1) := by
      have hv := (tendsto_const_nhds (x := (1 : ℝ))).sub hti
      rw [sub_zero] at hv
      refine hv.congr' ?_
      filter_upwards [hlarge] with j hj
      obtain ⟨hkj, htj, hnj⟩ := hj
      have htn : t j - 1 ≤ n j := (Nat.sub_le _ _).trans ((Nat.le_mul_of_pos_left _ hkj).trans hnj)
      have hT : (t j : ℝ) ≠ 0 := (Nat.cast_pos.mpr htj).ne'
      simp only [Function.comp_apply, Nat.cast_sub htn, Nat.cast_sub htj, Nat.cast_one]
      field_simp
      ring
    have hratio := tendsto_choose_ratio hk ht hn hd (Eventually.of_forall (fun j => Nat.sub_le _ _))
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).congr' ?_
    filter_upwards [hlarge] with j hj
    obtain ⟨hkj, htj, hnj⟩ := hj
    have hkn' := (Nat.le_mul_of_pos_right (k j) htj).trans hnj
    have hchoose : ((n j).choose (k j) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn')).ne'
    have hle : (n j - (t j - 1)).choose (k j) ≤ (n j).choose (k j) :=
      Nat.choose_le_choose _ (Nat.sub_le _ _)
    simp only [Nat.cast_sub hle, sub_div, div_self hchoose]


private theorem star_mono_from {k t a b : ℕ} (hk : 1 ≤ k) (hat : t - 1 ≤ a) (hab : a ≤ b) :
    a.choose k - (a - (t - 1)).choose k ≤ b.choose k - (b - (t - 1)).choose k := by
  cases k with
  | zero => omega
  | succ r =>
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      have heq : b + 1 - (t - 1) = (b - (t - 1)).succ := by omega
      have hmid := Nat.choose_le_choose r (Nat.sub_le b (t - 1))
      rw [heq, Nat.choose_succ_succ, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one] at *
      omega

/-- The limiting crossing point `a = -log (1-exp(-1))` is strictly positive. -/
theorem critical_constant_pos : 0 < -Real.log (1 - Real.exp (-1)) := by
  have hp : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  exact neg_pos.mpr (Real.log_neg hp (sub_lt_self 1 (Real.exp_pos _)))

private theorem critical_constant_eq :
    Real.exp (-(-Real.log (1 - Real.exp (-1)))) = 1 - Real.exp (-1) := by
  rw [neg_neg, Real.exp_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))]

private theorem comparison_at_floor
    (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop) (hc : 0 ≤ c) :
    let p := fun j => k j * t j + ⌊c * (t j : ℝ)⌋₊
    (c < -Real.log (1 - Real.exp (-1)) → ∀ᶠ j in atTop,
      (p j).choose (k j) - (p j - (t j - 1)).choose (k j) < (k j * t j - 1).choose (k j)) ∧
    (-Real.log (1 - Real.exp (-1)) < c → ∀ᶠ j in atTop,
      (k j * t j - 1).choose (k j) < (p j).choose (k j) - (p j - (t j - 1)).choose (k j)) := by
  intro p
  have hkn : ∀ᶠ j in atTop, k j * t j ≤ p j :=
    Eventually.of_forall (fun _ => Nat.le_add_right _ _)
  have hp : Tendsto (fun j => ((p j - k j * t j : ℕ) : ℝ) / t j) atTop (𝓝 c) := by
    simpa only [p, Nat.add_sub_cancel_left, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop hc).comp (tendsto_natCast_atTop_atTop.comp ht)
  have hd : ∀ᶠ j in atTop, (0 : ℝ) < (p j).choose (k j) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1), hkn] with j htj hnj
    exact Nat.cast_pos.mpr (Nat.choose_pos ((Nat.le_mul_of_pos_right _ htj).trans hnj))
  obtain ⟨hC, hS⟩ := tendsto_candidate_ratios hk ht hkn hp
  constructor
  · intro ha
    have hlt : 1 - Real.exp (-1) < Real.exp (-c) :=
      critical_constant_eq ▸ Real.exp_lt_exp.mpr (neg_lt_neg ha)
    filter_upwards [hS.eventually_lt hC hlt, hd] with j hj hj'
    exact_mod_cast (div_lt_div_iff_of_pos_right hj').mp hj
  · intro ha
    have hlt : Real.exp (-c) < 1 - Real.exp (-1) :=
      critical_constant_eq ▸ Real.exp_lt_exp.mpr (neg_lt_neg ha)
    filter_upwards [hC.eventually_lt hS hlt, hd] with j hj hj'
    exact_mod_cast (div_lt_div_iff_of_pos_right hj').mp hj


/-- The excess over `kt` and the limiting densities of both candidates at `nc - 1` or `nc`.
Only the crossing inequalities at the two critical sizes are needed. The choice of side
may vary with the index. -/
theorem tendsto_critical_limits {nc : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop)
    (hcritical : ∀ᶠ j in atTop, k j * t j ≤ n j ∧ n j ≤ nc j ∧ nc j ≤ n j + 1 ∧
      (nc j - 1).choose (k j) - (nc j - 1 - (t j - 1)).choose (k j) <
        (k j * t j - 1).choose (k j) ∧
      (k j * t j - 1).choose (k j) ≤ (nc j).choose (k j) - (nc j - (t j - 1)).choose (k j)) :
    Tendsto (fun j => ((n j - k j * t j : ℕ) : ℝ) / t j) atTop
      (𝓝 (-Real.log (1 - Real.exp (-1)))) ∧
    Tendsto (fun j => ((k j * t j - 1).choose (k j) : ℝ) / (n j).choose (k j))
      atTop (𝓝 (1 - Real.exp (-1))) ∧
    Tendsto (fun j => (↑((n j).choose (k j) - (n j - (t j - 1)).choose (k j) : ℕ) : ℝ) /
      (n j).choose (k j)) atTop (𝓝 (1 - Real.exp (-1))) := by
  have hkn : ∀ᶠ j in atTop, k j * t j ≤ n j := hcritical.mono (fun _ hj => hj.1)
  have hpos : ∀ᶠ j in atTop, 1 ≤ k j := hk.eventually (eventually_ge_atTop 1)
  have hfloor : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun j => (⌊x * (t j : ℝ)⌋₊ : ℝ) / t j) atTop (𝓝 x) :=
    fun _ hx => (tendsto_nat_floor_mul_div_atTop hx).comp (tendsto_natCast_atTop_atTop.comp ht)
  have hlim : Tendsto (fun j => ((n j - k j * t j : ℕ) : ℝ) / t j) atTop
      (𝓝 (-Real.log (1 - Real.exp (-1)))) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨x, hmx, hxa⟩ := exists_between (max_lt hb critical_constant_pos)
      obtain ⟨hbx, hx⟩ := max_lt_iff.mp hmx
      filter_upwards [hcritical, hpos, (comparison_at_floor hk ht hx.le).1 hxa,
          (hfloor x hx.le).eventually_const_lt hbx] with j hj hkj hcomp hfj
      obtain ⟨h1, h2, h3, _, h5⟩ := hj
      let p := k j * t j + ⌊x * (t j : ℝ)⌋₊
      have htj := Nat.le_mul_of_pos_left (t j) hkj
      have hp : p < nc j := by
        by_contra! h
        exact (not_le.mpr hcomp) (h5.trans (star_mono_from hkj (by omega) h))
      have hle : ⌊x * (t j : ℝ)⌋₊ ≤ n j - k j * t j := by unfold p at hp; omega
      exact lt_of_lt_of_le hfj (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))
    · intro b hb
      obtain ⟨x, hax, hxb⟩ := exists_between hb
      have hx := (critical_constant_pos.trans hax).le
      filter_upwards [hcritical, hpos, (comparison_at_floor hk ht hx).2 hax,
          (hfloor x hx).eventually_lt_const hxb] with j hj hkj hcomp hfj
      obtain ⟨h1, h2, h3, h4, _⟩ := hj
      let p := k j * t j + ⌊x * (t j : ℝ)⌋₊
      have htj := Nat.le_mul_of_pos_left (t j) hkj
      have hp : nc j ≤ p := by
        by_contra! h
        have htp : t j - 1 ≤ p := by unfold p; omega
        exact (not_le.mpr (h4.trans hcomp)) (star_mono_from hkj htp (by omega))
      have hle : n j - k j * t j ≤ ⌊x * (t j : ℝ)⌋₊ := by unfold p at hp; omega
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)) hfj
  have hr := tendsto_candidate_ratios hk ht hkn hlim
  rw [critical_constant_eq] at hr
  exact ⟨hlim, hr⟩


/-- An exponential expansion with a remainder gives strict rational bounds for the crossing
point. -/
theorem critical_constant_bounds :
    (0.45 : ℝ) < -Real.log (1 - Real.exp (-1)) ∧ -Real.log (1 - Real.exp (-1)) < 0.47 := by
  have h1 := abs_le.mp (Real.exp_bound (x := -1) (n := 7) (by norm_num) (by decide))
  have h2 := abs_le.mp (Real.exp_bound (x := -0.45) (n := 5) (by norm_num) (by decide))
  have h3 := abs_le.mp (Real.exp_bound (x := -0.47) (n := 5) (by norm_num) (by decide))
  norm_num [sum_range_succ, Nat.factorial] at h1 h2 h3
  have hp : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  constructor
  · suffices Real.log (1 - Real.exp (-1)) < -0.45 by linarith
    rw [Real.log_lt_iff_lt_exp hp]
    linarith
  · suffices -0.47 < Real.log (1 - Real.exp (-1)) by linarith
    rw [Real.lt_log_iff_exp_lt hp]
    linarith

/-- Convert the limiting location into an eventual window expressed entirely in natural
numbers. -/
theorem eventually_critical_window
    (ht : Tendsto t atTop atTop)
    (hlim : Tendsto (fun j => ((n j - k j * t j : ℕ) : ℝ) / t j) atTop
      (𝓝 (-Real.log (1 - Real.exp (-1))))) :
    ∀ᶠ j in atTop, 45 * t j ≤ 100 * (n j - k j * t j) ∧ 100 * (n j - k j * t j) ≤ 47 * t j := by
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hlim.eventually_const_lt critical_constant_bounds.1,
    hlim.eventually_lt_const critical_constant_bounds.2] with j htj h1 h2
  have hT : (0 : ℝ) < t j := Nat.cast_pos.mpr htj
  rw [lt_div_iff₀ hT] at h1
  rw [div_lt_iff₀ hT] at h2
  have hl : 45 * (t j : ℝ) ≤ 100 * ↑(n j - k j * t j) := by linarith
  have hu : 100 * (↑(n j - k j * t j) : ℝ) ≤ 47 * (t j : ℝ) := by linarith
  exact_mod_cast And.intro hl hu

end LargeKT

