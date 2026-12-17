module

public import Common.LinearProjection
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exchangeability outside a finite collection of marked coordinates. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

def markedProduct (z : ℕ → ℂ) (A E : Edge) : ℂ :=
  ∏ i ∈ A, if i ∈ E then z i else 1

def sliceMean (n k : ℕ) (f : Edge → ℂ) : ℂ :=
  (∑ E ∈ slice n k, f E) / (n.choose k : ℂ)

def hitMean (n k : ℕ) (f : Edge → ℂ) (i : ℕ) : ℂ :=
  (∑ E ∈ pointSlice (range n) k i, f E) / (n.choose k : ℂ)

variable {i j n k t : ℕ} {A : Edge} {z : ℕ → ℂ} {f : Edge → ℂ}

theorem norm_marked (hz : ∀ i, ‖z i‖ ≤ 1) (A E : Edge) : ‖markedProduct z A E‖ ≤ 1 := by
  apply (Finset.norm_prod_le ..).trans
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  split
  · exact hz _
  · simp

theorem norm_sliceMean (hf : ∀ E, ‖f E‖ ≤ 1) (n k : ℕ) : ‖sliceMean n k f‖ ≤ 1 := by
  rw [sliceMean, norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact (norm_sum_le_of_le _ (fun E _ => hf E)).trans_eq (by simp)

theorem norm_hitMean (hf : ∀ E, ‖f E‖ ≤ 1) (hk : 1 ≤ k) (hn : k ≤ n) (hi : i < n) :
    ‖hitMean n k f i‖ ≤ (k : ℝ) / n := by
  rw [hitMean, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hn))).mpr
  apply (norm_sum_le_of_le _ (fun E _ => hf E)).trans_eq
  rw [sum_const, nsmul_eq_mul, mul_one, pointSlice_ratio hk (mem_range.mpr hi),
    card_powersetCard, card_range]

theorem hitMean_sum (n k : ℕ) (f : Edge → ℂ) :
    ∑ i ∈ range n, hitMean n k f i = (k : ℂ) * sliceMean n k f := by
  unfold hitMean sliceMean pointSlice slice
  simp_rw [div_eq_mul_inv, ← sum_mul, ← mul_assoc, sum_filter]
  rw [sum_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro E he
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, hc, nsmul_eq_mul]

theorem hitMean_eq (hi : i < n) (hj : j < n) (hia : i ∉ A) (hja : j ∉ A) :
    hitMean n k (markedProduct z A) i = hitMean n k (markedProduct z A) j := by
  let e := (Equiv.swap i j).toEmbedding
  have he : (range n).map e = range n := ground_swap (mem_range.mpr hi) (mem_range.mpr hj)
  have hmap {x y : ℕ} (hxy : Equiv.swap i j x = y)
      {E : Edge} (hE : E ∈ pointSlice (range n) k x) :
      E.map e ∈ pointSlice (range n) k y := by
    obtain ⟨hE, hx⟩ := mem_filter.mp hE
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hE
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(map_subset_map.mpr hs).trans_eq he,
      by rw [card_map, hc]⟩, mem_map.mpr ⟨x, hx, hxy⟩⟩
  have hinv (E : Edge) : (E.map e).map e = E := by ext; simp [e, mem_map_equiv]
  rw [hitMean, hitMean]
  congr 1
  refine sum_bij' (fun E _ => E.map e) (fun E _ => E.map e)
    (fun _ h => hmap (Equiv.swap_apply_left ..) h)
    (fun _ h => hmap (Equiv.swap_apply_right ..) h) (fun E _ => hinv E) (fun E _ => hinv E) ?_
  intro E _
  apply prod_congr rfl
  intro x hx
  simp [e, mem_map_equiv, Equiv.swap_apply_of_ne_of_ne
    (ne_of_mem_of_not_mem hx hia) (ne_of_mem_of_not_mem hx hja)]

theorem hitMean_error (hk : 1 ≤ k) (ht : 2 ≤ t) (hn : k*t ≤ n) (hu : n ≤ k*t+t)
    (hi : i < n) (hia : i ∉ A) (ha : A ⊆ range n) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖hitMean n k (markedProduct z A) i - sliceMean n k (markedProduct z A) / t‖ ≤
      (2 * (#A : ℝ) / t + 1) / n := by
  let H := hitMean n k (markedProduct z A)
  let φ := sliceMean n k (markedProduct z A)
  have hsum : ∑ j ∈ A, (H i - H j) = (n : ℂ) * H i - k * φ := by
    rw [sum_subset ha (fun j hj hja => sub_eq_zero.mpr
      (hitMean_eq hi (mem_range.mp hj) hia hja)),
      sum_sub_distrib, sum_const, nsmul_eq_mul, card_range]
    rw [show ∑ j ∈ range n, H j = _ from hitMean_sum n k (markedProduct z A)]
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' := (Nat.le_mul_of_pos_right k (by omega : 0 < t)).trans hn
  have hhit (j) (hj : j < n) : ‖H j‖ ≤ 1/(t:ℝ) := by
    apply (norm_hitMean (norm_marked hz A) hk hk' hj).trans
    rw [div_le_div_iff₀ hn' ht', one_mul]
    exact_mod_cast hn
  have hbound : ‖(n : ℂ) * H i - k * φ‖ ≤ 2 * (#A : ℝ) / t := by
    rw [← hsum]
    have haux (j) (hj : j ∈ A) : ‖H i - H j‖ ≤ 2 / (t:ℝ) :=
      (norm_sub_le ..).trans ((add_le_add (hhit i hi) (hhit j (mem_range.mp (ha hj)))).trans_eq (by ring))
    exact (norm_sum_le_of_le A haux).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring)
  have hb : ‖(k : ℂ) - n / (t : ℂ)‖ ≤ 1 := by
    have hl : (k : ℝ) ≤ n / (t : ℝ) := (le_div_iff₀ ht').mpr (by exact_mod_cast hn)
    have hr : (n : ℝ) / t ≤ k + 1 := by
      rw [div_le_iff₀ ht', add_mul, one_mul]
      exact_mod_cast hu
    rw [show (k : ℂ) - n / (t : ℂ) = ↑((k : ℝ) - n / t) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  change ‖H i - φ / t‖ ≤ _
  rw [le_div_iff₀ hn', mul_comm, ← Complex.norm_natCast, ← norm_mul]
  rw [show (n : ℂ) * (H i - φ / t) = (n * H i - k * φ) + (k - n / (t : ℂ)) * φ by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  exact add_le_add hbound ((mul_le_of_le_one_left (norm_nonneg _) hb).trans
    (norm_sliceMean (norm_marked hz A) n k))

theorem expose_mark (hia : i ∉ A) (z : ℕ → ℂ) (n k : ℕ) :
    sliceMean n k (markedProduct z (insert i A)) =
      sliceMean n k (markedProduct z A) + (z i - 1) * hitMean n k (markedProduct z A) i := by
  have he (E : Edge) : markedProduct z (insert i A) E = markedProduct z A E +
      (z i - 1) * (if i ∈ E then markedProduct z A E else 0) := by
    unfold markedProduct
    rw [prod_insert hia]
    split <;> ring
  unfold sliceMean hitMean pointSlice slice
  simp_rw [he, sum_add_distrib, ← mul_sum, ← sum_filter]
  ring

theorem small_complex_jump {z : ℂ} (ht : 2 ≤ t) (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp ((z-1) / t)‖ ≤ 1 ∧
    ‖Complex.exp ((z-1) / t) - 1 - (z-1) / t‖ ≤ 4 / (t:ℝ)^2 := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have h2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hl : ‖z - 1‖ ≤ 2 := (norm_sub_le ..).trans (by rw [norm_one]; linarith)
  have h : ‖(z - 1) / (t : ℂ)‖ ≤ 2 / (t:ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hl ht'.le
  constructor
  · rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hreal : z.re ≤ 1 := (Complex.re_le_norm _).trans hz
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht'.le
  · apply (Complex.norm_exp_sub_one_sub_id_le (h.trans ((div_le_one ht').mpr h2))).trans
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    rw [div_pow]
    norm_num

def markError (n t L : ℕ) := 2 * (2 * (L:ℝ) / t + 1) / n + 4 / (t:ℝ)^2

theorem mark_step (hk : 1 ≤ k) (ht : 2 ≤ t) (hn : k*t ≤ n) (hu : n ≤ k*t+t)
    (hi : i < n) (hia : i ∉ A) (ha : A ⊆ range n) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖sliceMean n k (markedProduct z (insert i A)) -
      Complex.exp ((z i-1) / t) * sliceMean n k (markedProduct z A)‖ ≤ markError n t #A := by
  let H := hitMean n k (markedProduct z A) i
  let φ := sliceMean n k (markedProduct z A)
  let u := z i - 1
  have hf : ‖φ‖ ≤ 1 := norm_sliceMean (norm_marked hz A) n k
  have hi' : ‖u‖ ≤ 2 := (norm_sub_le ..).trans (by rw [norm_one]; linarith [hz i])
  rw [expose_mark hia]
  change ‖φ + u * H - Complex.exp (u / t) * φ‖ ≤ _
  rw [show φ + u * H - Complex.exp (u / t) * φ =
    u * (H - φ / t) - (Complex.exp (u / t) - 1 - u/t) * φ by ring]
  apply (norm_sub_le ..).trans
  rw [norm_mul, norm_mul, markError, mul_div_assoc]
  exact add_le_add (mul_le_mul hi' (hitMean_error hk ht hn hu hi hia ha hz)
    (norm_nonneg _) (by norm_num)) ((mul_le_of_le_one_right (norm_nonneg _) hf).trans
      (small_complex_jump ht (hz i)).2)

theorem marked_poisson (hk : 1 ≤ k) (ht : 2 ≤ t) (hn : k*t ≤ n) (hu : n ≤ k*t+t)
    (ha : A ⊆ range n) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖sliceMean n k (markedProduct z A) -
      Complex.exp (∑ i ∈ A, (z i - 1) / t)‖ ≤ (#A : ℝ) * markError n t #A := by
  induction A using Finset.induction_on with
  | empty =>
    have hkn := (Nat.le_mul_of_pos_right k (by omega : 0 < t)).trans hn
    have hp : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    simp [sliceMean, markedProduct, hp]
  | @insert i A hia ih =>
    obtain ⟨hi, ha⟩ := insert_subset_iff.mp ha
    let u := Complex.exp ((z i - 1) / t)
    rw [sum_insert hia, Complex.exp_add, card_insert_of_notMem hia, Nat.cast_succ]
    have hmon : markError n t #A ≤ markError n t (#A + 1) := by
      unfold markError
      gcongr
      omega
    have hnorm : ‖u‖ ≤ 1 := (small_complex_jump ht (hz i)).1
    have hstep := mark_step hk ht hn hu (mem_range.mp hi) hia ha hz
    apply (norm_sub_le_norm_sub_add_norm_sub _ (u * sliceMean n k (markedProduct z A)) _).trans
    rw [← mul_sub, norm_mul, add_mul, one_mul, add_comm (_ * markError ..)]
    exact add_le_add (hstep.trans hmon)
      ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
        ((ih ha).trans (mul_le_mul_of_nonneg_left hmon (Nat.cast_nonneg _))))

end

end LargeKT
