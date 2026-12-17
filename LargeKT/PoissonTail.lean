module

public import LargeKT.NegativePart

/-! The first two Poisson atoms and the size-bias identity used for the
loss on the nonnegative half-axis. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LargeKT.Halfline

open Canonical Barrier

noncomputable section

def q := Real.exp (-1)
def α := 1 - q
def rate : ℝ≥0 := intensity.toNNReal
abbrev Z := poissonMeasure rate

theorem rate_eq : (rate : ℝ) = intensity :=
  Real.coe_toNNReal _ intensity_pos.le

theorem q_bounds : 0.3678 ≤ q ∧ q ≤ 0.368 := by
  rw [q, Real.exp_neg, ← one_div]
  constructor
  · rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [exp_one_bounds.2]
  · rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [exp_one_bounds.1]

theorem α_bounds : 0.632 ≤ α ∧ α ≤ 0.6322 := by
  unfold α
  constructor <;> linarith [q_bounds.1,q_bounds.2]

theorem α_pos : 0 < α := by linarith [α_bounds.1]

theorem atom_zero : Z.real {0} = α := by
  rw [Z, poissonMeasure_real_singleton, rate_eq, intensity, neg_neg, Real.exp_log (show 0 < 1 - Real.exp (-1) from α_pos)]
  simp [α, q]

theorem atom_one : Z.real {1} = α * intensity := by
  have he : Real.exp (-intensity) = α := by
    rw [intensity, neg_neg, Real.exp_log (show 0 < 1 - Real.exp (-1) from α_pos)]
    rfl
  rw [Z, poissonMeasure_real_singleton, rate_eq, he]
  simp

theorem two_or_more : Z.real {n : ℕ | 2 ≤ n} = q - α*intensity := by
  have he : {n : ℕ | 2 ≤ n} = ({0} ∪ {1} : Set ℕ)ᶜ := by
    ext n; simp; omega
  rw [he, measureReal_compl (by measurability), probReal_univ,
    measureReal_union (by simp) (measurableSet_singleton _), atom_zero, atom_one, α]
  ring

theorem poisson_size_int : Integrable (fun n : ℕ => (n : ℝ)) Z := by
  have h := (poisson_exponential 1).first
  rw [poissonLaw, Measure.coe_toProbabilityMeasure, Measure.map_map (by fun_prop) (by fun_prop)] at h
  have h' := h.comp_measurable (by fun_prop)
  simpa [Z, rate, Function.comp_def] using! h'.neg

theorem poisson_palm (f : ℕ → ℝ) (hf : Integrable (fun n => f (n+1)) Z) :
    (∫ n, (n:ℝ) * f n ∂Z) = intensity * ∫ n, f (n+1) ∂Z := by
  let a := fun n : ℕ => Real.exp (-(rate:ℝ)) * (rate:ℝ)^n / n.factorial
  have he (n : ℕ) : a (n+1) * (((n+1:ℕ):ℝ) * f (n+1)) = intensity * (a n * f (n+1)) := by
    unfold a
    rw [← rate_eq, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  have hs : Summable (fun n : ℕ => a (n+1) * (((n+1:ℕ):ℝ) * f (n+1))) := by
    simp_rw [he]
    exact ((hasSum_integral_poissonMeasure hf).summable.mul_left intensity)
  rw [Z, integral_poissonMeasure, integral_poissonMeasure]
  simp only [smul_eq_mul]
  change ∑' n : ℕ, a n * ((n:ℝ) * f n) = intensity * ∑' n : ℕ, a n * f (n+1)
  rw [tsum_eq_zero_add' (f := fun n => a n * ((n:ℝ) * f n)) hs,
    Nat.cast_zero, zero_mul, mul_zero, zero_add, ← tsum_mul_left]
  exact tsum_congr he

def hit (ρ x : ℝ) := ∫ n, below 0 (x-ρ*n) ∂Z
def nextHit (ρ x : ℝ) := ∫ n, below ρ (x-ρ*n) ∂Z
def negPay (ρ x : ℝ) := ∫ n, shortfall 0 (x-ρ*n) ∂Z

theorem hit_int (a ρ x : ℝ) : Integrable (fun n : ℕ => below a (x-ρ*n)) Z := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
  exact Eventually.of_forall fun n => by
    rw [Real.norm_of_nonneg (below_nonneg ..)]
    exact below_le ..

theorem negPay_eq (ρ x : ℝ) : negPay ρ x = intensity*ρ*nextHit ρ x - x * hit ρ x := by
  let f := fun n : ℕ => below 0 (x-ρ*n)
  have he : (fun n => f (n+1)) = fun n : ℕ => below ρ (x-ρ*n) := by
    funext n
    unfold f
    rw [below_formula, below_formula, Nat.cast_add, Nat.cast_one]
    split_ifs <;> linarith
  have hf : Integrable (fun n => f (n+1)) Z := he.symm ▸ hit_int ρ ρ x
  have hi : Integrable (fun n : ℕ => (n : ℝ) * f n) Z := by
    refine poisson_size_int.mono' (by fun_prop) (Eventually.of_forall fun n => ?_)
    rw [norm_mul, Real.norm_of_nonneg (below_nonneg ..)]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (below_le ..)
  have hh : shortfall 0 ∘ (fun n : ℕ => x - ρ*n) = fun n : ℕ => ρ*((n:ℝ)*f n) - x * f n := by
    funext n; dsimp [f, shortfall]; ring
  change (∫ n, (shortfall 0 ∘ (fun n : ℕ => x - ρ*n)) n ∂Z) = _
  rw [hh, integral_sub (hi.const_mul _) ((hit_int 0 ρ x).const_mul _),
    integral_const_mul, integral_const_mul, poisson_palm f hf, he]
  unfold nextHit hit
  ring

variable {ρ x : ℝ}

theorem hit_nonneg (ρ x : ℝ) : 0 ≤ hit ρ x :=
  integral_nonneg (fun _ => below_nonneg ..)

theorem hit_negative (hr : 0 < ρ) (hx : x < 0) : hit ρ x = 1 := by
  have he (n : ℕ) : below 0 (x-ρ*n) = 1 := by
    rw [below_formula, ite_eq_left (by linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) n)])]
  simp [hit, he]

theorem hit_first (hr : 0 < ρ) (hx : 0 ≤ x) (hx' : x < ρ) : hit ρ x = q := by
  have he (n : ℕ) : below 0 (x-ρ*n) = ({0} : Set ℕ)ᶜ.indicator (1 : ℕ → ℝ) n := by
    rw [below_formula]
    by_cases hn : n = 0
    · simp [hn, not_lt.mpr hx]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hl : x - ρ*n < 0 := by nlinarith
    simp [hl, indicator_of_mem, hn]
  simp_rw [hit, he]
  rw [integral_indicator_one (by measurability), measureReal_compl (by measurability), probReal_univ,
    atom_zero, α]
  ring

theorem hit_second (hr : 0 < ρ) (hx : ρ ≤ x) (hx' : x < 2*ρ) :
    hit ρ x = q - α*intensity := by
  have he (n : ℕ) : below 0 (x-ρ*n) = {k : ℕ | 2 ≤ k}.indicator (1 : ℕ → ℝ) n := by
    rw [below_formula]
    by_cases hn : 2 ≤ n
    · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      rw [ite_eq_left (by nlinarith : x-ρ*n < 0), indicator_of_mem hn]
      rfl
    · have hn' : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
      rw [ite_eq_right (by nlinarith : ¬ x-ρ*n < 0), indicator_of_notMem hn]
  simp_rw [hit, he]
  exact (integral_indicator_one (by measurability)).trans two_or_more

theorem hit_mono (ρ : ℝ) : Antitone (hit ρ) := by
  intro u v huv
  apply integral_mono (hit_int 0 ρ v) (hit_int 0 ρ u)
  intro n
  dsimp only
  rw [below_formula, below_formula]
  split_ifs <;> linarith

theorem next_eq (ρ x : ℝ) : nextHit ρ x = hit ρ (x-ρ) := by
  unfold nextHit hit
  apply integral_congr_ae
  filter_upwards with n
  simp only [below_formula]
  split_ifs <;> linarith

theorem scale_ineq (hr : 0 < ρ) (x : ℝ) :
    α * ρ * below 0 x ≤ ρ * (hit ρ x - q) + α * intensity * (shortfall 0 x + x) := by
  have hp := mul_pos α_pos intensity_pos
  rw [shortfall, below_formula]
  rcases lt_or_ge x 0 with h | h
  · rw [ite_eq_left h, hit_negative hr h, α]
    exact le_of_eq (by ring)
  rw [ite_eq_right (not_lt.mpr h)]
  rcases lt_or_ge x ρ with h1 | h1
  · rw [hit_first hr h h1]
    linarith [mul_nonneg hp.le h]
  rcases lt_or_ge x (2*ρ) with h2 | h2
  · rw [hit_second hr h1 h2]
    linarith [mul_le_mul_of_nonneg_left h1 hp.le]
  have hc : q ≤ 2*(α * intensity) := by
    linarith [q_bounds.2, mul_le_mul α_bounds.1 intensity_bounds.1 (by norm_num) α_pos.le]
  linarith [mul_le_mul_of_nonneg_left h2 hp.le, mul_le_mul_of_nonneg_left hc hr.le,
    mul_nonneg hr.le (hit_nonneg ρ x)]

theorem tail_two_constants :
    0.168 * intensity ≤ q - α * intensity ∧ q ≤
      intensity * (1 - 0.168 / 2) * (α + α * intensity) := by
  have h1 := mul_le_mul α_bounds.2 intensity_bounds.2 intensity_pos.le (by norm_num)
  have h2 := mul_le_mul α_bounds.1 intensity_bounds.1 (by norm_num) α_pos.le
  constructor
  · linarith [q_bounds.1, intensity_bounds.2]
  · have h3 := mul_le_mul (mul_le_mul_of_nonneg_right intensity_bounds.1
      (by norm_num : (0:ℝ) ≤ 1 - 0.168 / 2)) (add_le_add α_bounds.1 h2)
      (by norm_num) (by have := intensity_pos; positivity)
    linarith [q_bounds.2]

theorem loss_ineq {L : ℝ} (hr : 0 < ρ) (hl : 2*ρ ≤ L) (x : ℝ) :
    α * (negPay ρ x - intensity * ρ * nextHit ρ x) ≤
      α * (shortfall 0 x - L * below 0 x) + L * (hit ρ x - q) +
        intensity * (L - 0.168*ρ) * (1 - nextHit ρ x) := by
  rw [negPay_eq, next_eq, shortfall, below_formula]
  rcases lt_or_ge x 0 with h | h
  · rw [ite_eq_left h, hit_negative hr h, hit_negative hr (by linarith : x-ρ < 0), α]
    exact le_of_eq (by ring)
  rw [ite_eq_right (not_lt.mpr h)]
  have hneg := mul_nonneg α_pos.le (mul_nonneg h (hit_nonneg ρ x))
  rcases lt_or_ge x ρ with h1 | h1
  · rw [hit_first hr h h1, hit_negative hr (by linarith : x-ρ < 0)]
    rw [hit_first hr h h1] at hneg
    linarith
  rcases lt_or_ge x (2*ρ) with h2 | h2
  · rw [hit_second hr h1 h2, hit_first hr (by linarith : 0 ≤ x-ρ) (by linarith : x-ρ < ρ),
      show 1-q=α from rfl]
    have hp := mul_le_mul h1 tail_two_constants.1 (by have := intensity_pos; positivity) h
    linarith only [mul_le_mul_of_nonneg_left hp α_pos.le]
  have hle : hit ρ (x-ρ) ≤ q - α*intensity := (hit_mono ρ (by linarith : ρ ≤ x-ρ)).trans_eq
    (hit_second hr le_rfl (by linarith))
  have hj : α + α*intensity ≤ 1-hit ρ (x-ρ) := by linarith [show 1-q = α from rfl]
  have hL : 0 < L := by linarith
  have hprod := mul_le_mul (by linarith : (1-0.168/2)*L ≤ L-0.168*ρ) hj
    (add_nonneg α_pos.le (mul_pos α_pos intensity_pos).le) (by linarith)
  linarith only [hneg, mul_nonneg hL.le (hit_nonneg ρ x),
    mul_le_mul_of_nonneg_left hprod intensity_pos.le,
    mul_le_mul_of_nonneg_left tail_two_constants.2 hL.le]

end

end LargeKT.Halfline
