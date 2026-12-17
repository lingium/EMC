module

public import LargeKT.Dense
public import LargeKT.Normalization

/-! Returning to actual edges from a centered score. The calculation uses
the exact finite population second moment, including its negative correction. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {n k t N : ℕ}

private theorem centering_sign (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hn : k*t ≤ n) (hu : n ≤ k*t + t) :
    let p := (k : ℝ) / n
    let q := ((k : ℝ)-1) / ((n : ℝ)-1)
    p * q - 2 * p / t + 1 / (t : ℝ)^2 ≤ 0 := by
  dsimp only
  have hnk := Nat.mul_le_mul_left k ht
  rw [Nat.mul_two] at hnk
  have hp : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hnp : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hkp : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hkn : (k : ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
  have hnn : (k : ℝ)*t ≤ n := by exact_mod_cast hn
  have huu : (n : ℝ) ≤ (k : ℝ)*t + t := by exact_mod_cast hu
  have h1 : ((n : ℝ) - k*t)^2 ≤ (t : ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (n : ℝ)-1 ≤ k*((n : ℝ)-k) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkp.le) (sub_nonneg.mpr hkn)]
  have h3 := mul_le_mul h1 h2 (sub_nonneg.mpr hnp.le) (sq_nonneg _)
  have hp' := sub_pos.mpr hnp
  have hpp := zero_lt_one.trans hnp
  field_simp
  apply (mul_le_mul_iff_left₀ hpp).mp
  linarith only [h3]

theorem centered_total_second (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hn : k*t ≤ n) (hu : n ≤ k*t + t) (w : ℕ → ℝ) :
    sqMean (slice n k) (fun E => (∑ i ∈ E, w i) - (∑ i ∈ range n, w i) / t) ≤
      (∑ i ∈ range n, (w i)^2) / t := by
  let p := (k : ℝ) / n
  let q := ((k : ℝ)-1) / ((n : ℝ)-1)
  let W := ∑ i ∈ range n, w i
  let U := ∑ i ∈ range n, (w i)^2
  let S := slice n k
  let f := fun E : Edge => ∑ i ∈ E, w i
  have hnk := Nat.mul_le_mul_left k ht
  rw [Nat.mul_comm] at hnk
  have hnr : 2 * k ≤ #(range n) := by rw [card_range]; omega
  have hs : S.Nonempty := slice_nonempty (by omega : k ≤ #(range n))
  have hmean : av S f = p * W := by
    simpa [S, slice, p, W, f] using linear_form_mean (by omega : 1 ≤ k)
      (by omega : k ≤ #(range n)) w
  have hvar : sqMean S f = p * (1-q) * U + p*q*W^2 := by
    simpa [S, slice, p, q, U, W, f] using linear_form_second hk hnr w
  have hid : sqMean S (fun E => f E - W/t) =
      p * (1-q) * U + (p*q - 2*p/t + 1/(t:ℝ)^2)*W^2 := by
    have he : ∀ E, (f E - W / t)^2 = (f E)^2 - 2 * (W / t) * f E + (W / t)^2 :=
      fun E => by ring
    unfold sqMean
    simp_rw [he]
    rw [av_add, av_sub, av_smul, av_const hs, hmean]
    unfold sqMean at hvar
    rw [hvar]
    ring
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := div_nonneg (by exact_mod_cast (show 0 ≤ (k : ℤ) - 1 by omega))
    (by exact_mod_cast (show 0 ≤ (n : ℤ) - 1 by omega))
  have hple : p ≤ 1 / t := by
    rw [show p = _ from rfl, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (by omega)), one_mul]
    exact_mod_cast hn
  have hu' : 0 ≤ U := sum_nonneg (fun _ _ => sq_nonneg _)
  have hcoeff : p * (1-q) ≤ 1 / t := by nlinarith [mul_nonneg hp hq]
  have hsign : p*q - 2*p/t + 1/(t:ℝ)^2 ≤ 0 := centering_sign hk ht hn hu
  change sqMean S (fun E => f E - W / t) ≤ U / t
  rw [hid, div_eq_mul_one_div U, mul_comm U]
  exact add_le_of_le_of_nonpos (mul_le_mul_of_nonneg_right hcoeff hu')
    (mul_nonpos_of_nonpos_of_nonneg hsign (sq_nonneg _))

def deviation (N t : ℕ) (w : ℕ → ℝ) (E : Edge) :=
  ∑ i ∈ range N, w i * ((if i ∈ E then 1 else 0) - 1 / t)

private def onCore (N : ℕ) (w : ℕ → ℝ) (i : ℕ) := if i < N then w i else 0

private theorem core_sum (hN : N ≤ n) (w : ℕ → ℝ) :
    ∑ i ∈ range n, onCore N w i = ∑ i ∈ range N, w i := by
  symm
  calc
    _ = ∑ i ∈ range N, onCore N w i := sum_congr rfl fun i hi => by
      simp [onCore, mem_range.mp hi]
    _ = _ := sum_subset (range_mono hN) (fun i _ hi => by
      simpa [onCore] using fun h => (hi (mem_range.mpr h)).elim)

private theorem deviation_eq (hN : N ≤ n) (w : ℕ → ℝ) (t : ℕ) (E : Edge) :
    deviation N t w E = (∑ i ∈ E, onCore N w i) - (∑ i ∈ range n, onCore N w i) / t := by
  rw [core_sum hN]
  unfold deviation
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_one_div]
  congr 1
  simp only [mul_ite, mul_one, mul_zero, onCore]
  rw [← sum_filter, ← sum_filter, filter_mem_eq_inter]
  congr 1
  ext i
  simp [and_comm]

theorem deviation_second (hk : 2 ≤ k) (ht : 2 ≤ t) (hn : k*t ≤ n) (hu : n ≤ k*t+t)
    (hN : N ≤ n) (w : ℕ → ℝ) :
    sqMean (slice n k) (deviation N t w) ≤ (∑ i ∈ range N, (w i)^2) / t := by
  have h := centered_total_second hk ht hn hu (onCore N w)
  have hsq : (∑ i ∈ range n, (onCore N w i)^2) = ∑ i ∈ range N, (w i)^2 := by
    rw [← core_sum hN]
    exact sum_congr rfl fun i _ => by unfold onCore; split <;> simp
  rw [hsq, ← funext (deviation_eq hN w t)] at h
  exact h

theorem deviation_first (hk : 2 ≤ k) (ht : 2 ≤ t) (hn : k*t ≤ n)
    (hN : N ≤ n) (w : ℕ → ℝ) :
    av (slice n k) (fun E => |deviation N t w E|) ≤ 2 * (∑ i ∈ range N, |w i|) / t := by
  let u := fun i => |onCore N w i|
  have hu : (∑ i ∈ range n, u i) = ∑ i ∈ range N, |w i| := by
    rw [← core_sum hN]
    exact sum_congr rfl fun i _ => by unfold u onCore; split <;> simp
  have hkn := (Nat.le_mul_of_pos_right k (by omega : 0 < t)).trans hn
  have hnr : k ≤ #(range n) := by simpa
  have hp : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hk' : ((k : ℝ) / n) ≤ 1 / t := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hp, one_mul]
    exact_mod_cast hn
  let C := (∑ i ∈ range n, u i) / (t : ℝ)
  have h1 : av (slice n k) (fun E => |deviation N t w E|) ≤
      av (slice n k) (fun E => (∑ i ∈ E, u i) + C) := by
    apply av_mono
    intro E _
    rw [deviation_eq hN]
    apply (abs_sub ..).trans
    rw [abs_div, abs_of_pos hp]
    exact add_le_add (abs_sum_le_sum_abs ..)
      (div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hp.le)
  apply h1.trans
  unfold slice
  rw [av_add, av_const (slice_nonempty hnr), linear_form_mean (by omega) hnr, card_range]
  unfold C
  rw [hu]
  have hpos : 0 ≤ ∑ i ∈ range N, |w i| := sum_nonneg (fun _ _ => abs_nonneg _)
  exact (add_le_add (mul_le_mul_of_nonneg_right hk' hpos) le_rfl).trans (le_of_eq (by ring))

def priceError (N t : ℕ) (w : ℕ → ℝ) := (∑ i ∈ range N, jumpEnergy (w i)) / t

theorem priceError_nonneg (N t : ℕ) (w : ℕ → ℝ) : 0 ≤ priceError N t w :=
  div_nonneg (sum_nonneg fun i _ => jumpEnergy_nonneg (w i)) (Nat.cast_nonneg _)

/-- Split off large prices before applying the variance bound. No second moment
of the large-price part is needed. -/
theorem deviation_event (hk : 2 ≤ k) (ht : 2 ≤ t) (hn : k*t ≤ n) (hu : n ≤ k*t+t)
    (hN : N ≤ n) (w : ℕ → ℝ) {B : Family} (h : ∀ E ∈ B, 1/4 ≤ deviation N t w E) :
    mass (slice n k) B ≤ 64 * priceError N t w := by
  let a := fun i => if (w i)^2 ≤ |w i| then w i else 0
  let b := fun i => w i - a i
  have he (i) : jumpEnergy (w i) = (a i)^2 + |b i| := by
    dsimp only [jumpEnergy, b, a]
    split
    · rename_i hi
      simp [min_eq_left hi]
    · rename_i hi
      simp [min_eq_right (le_of_not_ge hi)]
  have hD (E) : deviation N t w E = deviation N t a E + deviation N t b E := by
    unfold deviation
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by unfold b; ring)
  let S := slice n k
  have hle : mass S B ≤ av S (fun E =>
      64 * (deviation N t a E)^2 + 8 * |deviation N t b E|) := by
    rw [← av_indicator]
    apply av_mono
    intro E _
    split
    · rename_i hm
      have hl := h E hm
      rw [hD] at hl
      nlinarith [le_abs_self (deviation N t b E), sq_nonneg (8 * deviation N t a E - 1)]
    · positivity
  rw [av_add, av_smul, av_smul] at hle
  apply hle.trans
  have h2 := deviation_second hk ht hn hu hN a
  unfold sqMean at h2
  apply (add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 64))
    (mul_le_mul_of_nonneg_left (deviation_first hk ht hn hN b) (by norm_num : (0 : ℝ) ≤ 8))).trans
  unfold priceError
  simp_rw [he, sum_add_distrib]
  have h0 : 0 ≤ (∑ i ∈ range N, |b i|) / (t : ℝ) :=
    div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _)
  rw [add_div, mul_div_assoc]
  linarith

end

end LargeKT
