module

public import Common.LinearProjection
public import LargeKT.StarLift

/-!
# Linear energy on slices with low point degrees

Symmetric transpositions express the fourth moment of a linear statistic through
differences of cubic functions. This reduces the calculation to the second moments
of the statistic itself and the sum of squared coefficients within an edge.
-/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q : Edge} {k i j : ℕ}

private def linValue (h : ℕ → ℝ) (E : Edge) := ∑ i ∈ E, h i

private theorem point_swap_sum (hi : i ∈ Q) (hj : j ∈ Q) (k : ℕ) (f : Edge → ℝ) :
    ∑ E ∈ pointSlice Q k i, f (E.map (Equiv.swap i j).toEmbedding) =
      ∑ E ∈ pointSlice Q k j, f E := by
  let τ := (Equiv.swap i j).toEmbedding
  have hinv (E : Edge) : (E.map τ).map τ = E := by
    ext x
    simp [τ, mem_map_equiv]
  refine sum_bij' (fun E _ => E.map τ) (fun E _ => E.map τ) ?_ ?_ (fun E _ => hinv E)
    (fun E _ => hinv E) (fun _ _ => rfl)
  · intro E hE
    obtain ⟨hE, hEi⟩ := mem_filter.mp hE
    exact mem_filter.mpr ⟨swap_inside hE hEi hj, by simpa [τ, mem_map_equiv]⟩
  · intro E hE
    obtain ⟨hE, hEj⟩ := mem_filter.mp hE
    unfold τ
    rw [Equiv.swap_comm]
    exact mem_filter.mpr ⟨swap_inside hE hEj hi, by simpa [mem_map_equiv]⟩

private theorem linValue_swap (h : ℕ → ℝ) {E : Edge} (hi : i ∈ E) (hj : j ∉ E) :
    linValue h (E.map (Equiv.swap i j).toEmbedding) = linValue h E - h i + h j := by
  unfold linValue
  rw [sum_map, ← sum_erase_add E _ hi, ← sum_erase_eq_sub hi]
  simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_left]
  congr 1
  refine sum_congr rfl ?_
  intro x hx
  rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hx).1
    (ne_of_mem_of_not_mem (mem_erase.mp hx).2 hj)]

private theorem cubic_swap_bound {a b u v : ℝ} (h : v = u ∨ v = u - a + b) :
    a * (u ^ 3 - v ^ 3) ≤ 3 * (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
  rcases h with rfl | h
  · rw [sub_self, mul_zero]
    positivity
  have h1 : a * (a - b) ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have h2 : 0 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith [sq_nonneg (u + v)]
  have h3 : u ^ 2 + u * v + v ^ 2 ≤ (3 / 2) * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
  calc
    _ = a * (a - b) * (u ^ 2 + u * v + v ^ 2) := by rw [h]; ring
    _ ≤ 2 * (a ^ 2 + b ^ 2) * ((3 / 2) * (u ^ 2 + v ^ 2)) :=
      mul_le_mul h1 h3 h2 (by positivity)
    _ = _ := by ring

private theorem point_cubic_bound (hi : i ∈ Q) (hj : j ∈ Q) (h : ℕ → ℝ) (k : ℕ) :
    h i * ((∑ E ∈ pointSlice Q k i, linValue h E ^ 3) -
      ∑ E ∈ pointSlice Q k j, linValue h E ^ 3) ≤
    3 * (h i ^ 2 + h j ^ 2) * ((∑ E ∈ pointSlice Q k i, linValue h E ^ 2) +
      ∑ E ∈ pointSlice Q k j, linValue h E ^ 2) := by
  rw [← point_swap_sum hi hj k (fun E => linValue h E ^ 3),
    ← point_swap_sum hi hj k (fun E => linValue h E ^ 2), ← sum_sub_distrib,
    ← sum_add_distrib, mul_sum, mul_sum]
  refine sum_le_sum ?_
  intro E hE
  have hEi := (mem_filter.mp hE).2
  refine cubic_swap_bound ?_
  by_cases hEj : j ∈ E
  · exact .inl (by rw [ground_swap hEi hEj])
  · exact .inr (linValue_swap h hEi hEj)

private theorem cubic_sum_bound (Q : Edge) (h y z : ℕ → ℝ) (h0 : ∑ i ∈ Q, h i = 0)
    (hc : ∀ i ∈ Q, ∀ j ∈ Q, h i * (y i - y j) ≤ 3 * (h i ^ 2 + h j ^ 2) * (z i + z j)) :
    (#Q : ℝ) * (∑ i ∈ Q, h i * y i) ≤
      6 * ((#Q : ℝ) * (∑ i ∈ Q, h i ^ 2 * z i) + (∑ i ∈ Q, h i ^ 2) * ∑ i ∈ Q, z i) := by
  have hh := sum_le_sum (s := Q) (fun i hi => sum_le_sum (s := Q) (fun j hj => hc i hi j hj))
  have heq (i j : ℕ) :
      3 * (h i ^ 2 + h j ^ 2) * (z i + z j) =
        3 * (h i ^ 2 * z i + h j ^ 2 * z i + h i ^ 2 * z j + h j ^ 2 * z j) := by ring
  simp only [heq, mul_sub, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, h0, zero_mul, sub_zero] at hh
  linarith


private theorem lin_fourth_mixed (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (h : ℕ → ℝ)
    (h0 : ∑ i ∈ Q, h i = 0) :
    let S := Q.powersetCard k
    let L := linValue h
    let W := linValue (fun i => h i ^ 2)
    av S (fun E => L E ^ 4) ≤ 6 * (av S (fun E => W E * L E ^ 2) +
      (k / (#Q : ℝ)) * (∑ i ∈ Q, h i ^ 2) * sqMean S L) := by
  intro S L W
  let y := fun i => ∑ E ∈ pointSlice Q k i, L E ^ 3
  let z := fun i => ∑ E ∈ pointSlice Q k i, L E ^ 2
  have hy : (∑ i ∈ Q, h i * y i) = ∑ E ∈ S, L E ^ 4 := by
    unfold y
    rw [← linear_slice_incidence]
    exact sum_congr rfl (fun E _ => by unfold L linValue; ring)
  have hz : (∑ i ∈ Q, h i ^ 2 * z i) = ∑ E ∈ S, W E * L E ^ 2 :=
    (linear_slice_incidence Q k (fun i => h i ^ 2) (fun E => L E ^ 2)).symm
  have htotal : (∑ i ∈ Q, z i) = k * ∑ E ∈ S, L E ^ 2 := by
    have hh := linear_slice_incidence Q k (fun _ => 1) (fun E => L E ^ 2)
    simp only [sum_const, nsmul_eq_mul, mul_one, one_mul] at hh
    unfold z
    rw [← hh, mul_sum]
    exact sum_congr rfl fun E hE => by rw [(mem_powersetCard.mp hE).2]
  have haux := cubic_sum_bound Q h y z h0 (fun _ hi _ hj => point_cubic_bound hi hj h k)
  rw [hy, hz, htotal] at haux
  have hSpos : (0 : ℝ) < #S := Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty (by omega)))
  have hQpos : (0 : ℝ) < #Q := Nat.cast_pos.mpr (by omega)
  unfold sqMean av
  field_simp
  linarith only [haux]

private theorem lin_fourth_unmixed (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (h : ℕ → ℝ)
    (h0 : ∑ i ∈ Q, h i = 0) :
    let S := Q.powersetCard k
    let L := linValue h
    let W := linValue (fun i => h i ^ 2)
    av S (fun E => L E ^ 4) ≤ 36 * sqMean S W +
      12 * ((k / (#Q : ℝ)) * (∑ i ∈ Q, h i ^ 2)) * sqMean S L := by
  intro S L W
  have hh : av S (fun E => 6 * (W E * L E ^ 2)) ≤
      av S (fun E => (1 / 2) * L E ^ 4 + 18 * W E ^ 2) := by
    apply av_mono
    intro E _
    nlinarith [sq_nonneg (L E ^ 2 - 6 * W E)]
  rw [av_smul, av_add, av_smul, av_smul] at hh
  change 6 * av S (fun E => W E * L E ^ 2) ≤
    (1 / 2) * av S (fun E => L E ^ 4) + 18 * sqMean S W at hh
  have hx := lin_fourth_mixed hk hQ h h0
  dsimp only at hx
  unfold S L W at *
  linarith only [hh, hx]

private theorem lin_second_bounds (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (h : ℕ → ℝ)
    (h0 : ∑ i ∈ Q, h i = 0) {δ : ℝ} (hδ : ∀ i ∈ Q, |h i| ≤ 2 * δ) :
    let S := Q.powersetCard k
    let W := linValue (fun i => h i ^ 2)
    let A := (k / (#Q : ℝ)) * (∑ i ∈ Q, h i ^ 2)
    let e := sqMean S (linValue h)
    A ≤ 2 * e ∧ sqMean S W ≤ 8 * δ ^ 2 * e + 4 * e ^ 2 := by
  intro S W A e
  let p := k / (#Q : ℝ)
  let q := ((k : ℝ) - 1) / ((#Q : ℝ) - 1)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (2 : ℝ) * k ≤ #Q := by exact_mod_cast hQ
  have hm0 : 0 < (#Q : ℝ) := by linarith
  have hm1 : 0 < (#Q : ℝ) - 1 := by linarith
  have hp : 0 ≤ p := div_nonneg (by positivity) hm0.le
  have hq : 0 ≤ q := div_nonneg (by linarith) hm1.le
  have hqp : q ≤ p := (div_le_div_iff₀ hm1 hm0).mpr (by linarith)
  have hph : p ≤ 1 / 2 := (div_le_iff₀ hm0).mpr (by linarith)
  have hA : 0 ≤ A := mul_nonneg hp (sum_nonneg fun _ _ => sq_nonneg _)
  have heq : e = (1 - q) * A := by
    unfold e S linValue
    rw [linear_form_second hk hQ h]
    dsimp only [A, q]
    rw [h0]
    ring
  have hAe : A ≤ 2 * e := by
    rw [heq]
    nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - q by linarith) hA]
  refine ⟨hAe, ?_⟩
  have h4 : (∑ i ∈ Q, (h i ^ 2) ^ 2) ≤ 4 * δ ^ 2 * ∑ i ∈ Q, h i ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hh : h i ^ 2 ≤ 4 * δ ^ 2 := by
      rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring]
      exact sq_le_sq.mpr ((hδ i hi).trans (le_abs_self _))
    exact (sq _).le.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  have hpair : p * q * (∑ i ∈ Q, h i ^ 2) ^ 2 ≤ A ^ 2 := by
    change _ ≤ (p * ∑ i ∈ Q, h i ^ 2) ^ 2
    rw [mul_pow, sq p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp hp) (sq_nonneg _)
  have hsingle : p * (1 - q) * (∑ i ∈ Q, (h i ^ 2) ^ 2) ≤ 4 * δ ^ 2 * A := by
    refine (mul_le_mul_of_nonneg_right (show p * (1 - q) ≤ p by nlinarith)
      (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left h4 hp).trans_eq (by unfold A p; ring)
  unfold W linValue S
  rw [linear_form_second hk hQ]
  refine (add_le_add hsingle hpair).trans ?_
  have hs := mul_le_mul_of_nonneg_left hAe (show (0 : ℝ) ≤ 4 * δ ^ 2 by positivity)
  have hsq : A ^ 2 ≤ (2 * e) ^ 2 := pow_le_pow_left₀ hA hAe 2
  linarith


/-- Fourth moment bound for the linear projection. -/
theorem linearPart_fourth (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family)
    {δ : ℝ} (hδ : ∀ i ∈ Q, pointDensity Q k F i ≤ δ) (hβ : mass (Q.powersetCard k) F ≤ δ) :
    let S := Q.powersetCard k
    let L := linearPart Q k F
    let e := sqMean S L
    av S (fun E => L E ^ 4) ≤ 288 * δ ^ 2 * e + 168 * e ^ 2 := by
  intro S L e
  let h := linearCoeff Q k F
  have h0 := sum_linearCoeff hk hQ F
  obtain ⟨hA, hW⟩ := lin_second_bounds hk hQ h h0
    (δ := δ) (fun _ hi => linearCoeff_bound hk hQ F hδ hβ hi)
  have he := sqMean_nonneg_slice S (linValue h)
  have hh := mul_le_mul_of_nonneg_right hA he
  refine le_trans (lin_fourth_unmixed hk hQ h h0) ?_
  change _ ≤ 288 * δ ^ 2 * sqMean S (linValue h) + 168 * sqMean S (linValue h) ^ 2
  unfold S at *
  linarith only [hh, hW]

/-- Apply convexity of the square twice to the average restricted to the family. -/
theorem truncated_fourth (S F : Family) (L : Edge → ℝ) :
    (av S (fun E => if E ∈ F then L E else 0)) ^ 4 ≤
      mass S F ^ 3 * av S (fun E => L E ^ 4) := by
  have hβ : 0 ≤ mass S F := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h4 : 0 ≤ av S (fun E => L E ^ 4) :=
    div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
  by_cases hn : (S ∩ F).Nonempty
  · have hn' : (0 : ℝ) < #(S ∩ F) := Nat.cast_pos.mpr (card_pos.mpr hn)
    have htrunc (g : Edge → ℝ) :
        av S (fun E => if E ∈ F then g E else 0) = mass S F * av (S ∩ F) g := by
      unfold av mass
      rw [← sum_filter, filter_mem_eq_inter, div_mul_eq_mul_div, mul_div_cancel₀ _ hn'.ne']
    have hbound : mass S F * av (S ∩ F) (fun E => L E ^ 4) ≤ av S (fun E => L E ^ 4) := by
      rw [← htrunc]
      exact av_mono (fun E _ => by split <;> simp [show 0 ≤ L E ^ 4 by positivity])
    have hav : (av (S ∩ F) L) ^ 4 ≤ av (S ∩ F) (fun E => L E ^ 4) := by
      have h1 := av_sq_le_sqMean hn L
      have h2 := av_sq_le_sqMean hn (fun E => L E ^ 2)
      have hlt := (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans h2
      simpa only [sqMean, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide] using hlt
    rw [htrunc, mul_pow, show mass S F ^ 4 = mass S F ^ 3 * mass S F by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hav hβ).trans hbound)
      (pow_nonneg hβ 3)
  · have hempty := not_nonempty_iff_eq_empty.mp hn
    have h0 : av S (fun E => if E ∈ F then L E else 0) = 0 := by
      rw [av, ← sum_filter, filter_mem_eq_inter, hempty, sum_empty, zero_div]
    rw [h0, zero_pow (by decide : 4 ≠ 0)]
    exact mul_nonneg (pow_nonneg hβ 3) h4

/-- For sparse families with low point degrees, linear energy is negligible relative to
density. This form avoids fractional powers. -/
theorem linearPart_energy_bound (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family)
    {δ : ℝ} (hδ : ∀ i ∈ Q, pointDensity Q k F i ≤ δ) (hβ : mass (Q.powersetCard k) F ≤ δ) :
    (sqMean (Q.powersetCard k) (linearPart Q k F)) ^ 3 ≤
      288 * (mass (Q.powersetCard k) F) ^ 3 * (mass (Q.powersetCard k) F + δ ^ 2) := by
  let S := Q.powersetCard k
  let L := linearPart Q k F
  let e := sqMean S L
  let β := mass S F
  have he : 0 ≤ e := sqMean_nonneg_slice _ _
  have hb : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have heβ : e ≤ β := linearPart_sqMean hk hQ F
  have h4 : av S (fun E => L E ^ 4) ≤ 288 * (β + δ ^ 2) * e := by
    refine (linearPart_fourth hk hQ F hδ hβ).trans ?_
    change 288 * δ ^ 2 * e + 168 * e ^ 2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_right heβ he]
  have hi := truncated_fourth S F L
  rw [← linearPart_energy_identity hk hQ F] at hi
  change e ^ 3 ≤ 288 * β ^ 3 * (β + δ ^ 2)
  rcases he.eq_or_lt with h0 | hp
  · rw [← h0, zero_pow (by decide : 3 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = e ^ 4 := by ring
    _ ≤ β ^ 3 * av S (fun E => L E ^ 4) := hi
    _ ≤ β ^ 3 * (288 * (β + δ ^ 2) * e) :=
      mul_le_mul_of_nonneg_left h4 (pow_nonneg hb 3)
    _ = _ := by ring

end

end LargeKT

