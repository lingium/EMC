module

public import LargeKT.SecondSwap

/-! A second-order estimate for disjoint sampling, using a polynomial of the
transition operator that kills the degree-one part. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q : Edge} {k d : ℕ} {f g : Edge → ℝ}

def pairing (S : Family) (f g : Edge → ℝ) := av S fun E => f E * g E

theorem two_pairing_le (S : Family) (f g : Edge → ℝ) :
    2 * pairing S f g ≤ sqMean S f + sqMean S g := by
  rw [pairing, sqMean, sqMean, ← av_smul, ← av_add]
  exact av_mono (fun E _ => by nlinarith [sq_nonneg (f E - g E)])

theorem pairing_cancelled (Q : Edge) (k d : ℕ) (f g : Edge → ℝ) :
    pairing (Q.powersetCard k) f (cancelled Q k d g) =
      (d / 2 : ℝ) * (pairing (Q.powersetCard k) (kernel Q k d g) (kernel Q k d f) +
        ((d : ℝ) * hitRatio Q k) * pairing (Q.powersetCard k) f (kernel Q k d g)) := by
  let A := Q.powersetCard k
  let T := kernel Q k d
  let a := (d : ℝ) * hitRatio Q k
  have he : pairing A f (cancelled Q k d g) = av A
      (fun E => (d / 2 : ℝ) * (f E * T (T g) E + a * (f E * T g E))) := by
    apply av_congr
    intro E _
    dsimp only [cancelled, T, a]
    ring
  rw [he, av_smul, av_add, av_smul]
  have ha : av A (fun E => f E * T (T g) E) = av A (fun E => T g E * T f E) :=
    kernel_adjoint Q k k d (T g) f
  rw [ha]
  rfl

theorem cancelled_adjoint (Q : Edge) (k d : ℕ) (f g : Edge → ℝ) :
    pairing (Q.powersetCard k) f (cancelled Q k d g) =
      pairing (Q.powersetCard k) g (cancelled Q k d f) := by
  rw [pairing_cancelled, pairing_cancelled, pairing, pairing, pairing, pairing,
    kernel_adjoint Q k k d g f]
  have h : av (Q.powersetCard k) (fun E => kernel Q k d g E * kernel Q k d f E) =
      av (Q.powersetCard k) (fun E => kernel Q k d f E * kernel Q k d g E) :=
    av_congr (fun _ _ => mul_comm ..)
  rw [h]

theorem cancelled_mean (h0 : av (Q.powersetCard k) f = 0) (hq : k + k ≤ #Q) (d : ℕ) :
    av (Q.powersetCard k) (cancelled Q k d f) = 0 := by
  unfold cancelled
  rw [av_smul, av_add, av_smul, kernel_mean hq, kernel_mean hq, h0]
  ring

private theorem bounded_after_cancellation (h : SecondBound Q k f) (hk : 2 ≤ k)
    (hd : 1 ≤ d) (hsize : d * k ≤ #Q - k) (h0 : av (Q.powersetCard k) f = 0) :
    sqMean (Q.powersetCard k) (cancelled Q k d f) ≤ (k : ℝ)^2 * k^2 := by
  have hl := Nat.le_mul_of_pos_left k hd
  have hq : k + k ≤ #Q := by omega
  have hm : av (Q.powersetCard k) (fun E => cancelled Q k d f E / k) = 0 := by
    simp_rw [div_eq_inv_mul, av_smul, cancelled_mean h0 hq d, mul_zero]
  have hb := (h.first hk hd hsize).bounded hm (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rw [sqMean, sqMean, ← av_smul]
  have hp : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply le_of_eq
  apply av_congr
  intro E _
  field_simp

theorem cancelled_contraction (h : SecondBound Q k f) (hk : 2 ≤ k)
    (hd : 1 ≤ d) (hsize : d * k ≤ #Q - k) (h0 : av (Q.powersetCard k) f = 0) :
    pairing (Q.powersetCard k) f (cancelled Q k d f) ≤ sqMean (Q.powersetCard k) f := by
  let S := Q.powersetCard k
  let P := cancelled Q k d
  let E := sqMean S
  have hl := Nat.le_mul_of_pos_left k hd
  have hq : k + k ≤ #Q := by omega
  by_contra! hbad
  have hinc : E f < E (P f) := by
    change E f < pairing S f (P f) at hbad
    have hle : 2 * pairing S f (P f) ≤ E f + E (P f) := two_pairing_le S f (P f)
    linarith
  let δ := E (P f) - E f
  have hδ : 0 < δ := sub_pos.mpr hinc
  have hiter : ∀ n : ℕ, ∃ g, SecondBound Q k g ∧ av S g = 0 ∧
      E f + n * δ ≤ E g ∧ E g + δ ≤ E (P g) := by
    intro n
    induction n with
    | zero => exact ⟨f, h, h0, by simp, by unfold δ; linarith⟩
    | succ n ih =>
      obtain ⟨g, hg, hm, he, he'⟩ := ih
      have heq : pairing S g (P (P g)) = E (P g) := by
        rw [show pairing S g (P (P g)) = pairing S (P g) (P g) from
          cancelled_adjoint Q k d g (P g)]
        simp only [pairing, E, sqMean, sq]
      have hstep : 2 * E (P g) ≤ E g + E (P (P g)) := heq ▸ two_pairing_le S g (P (P g))
      refine ⟨P g, hg.step hk hd hsize, cancelled_mean hm hq d, ?_, ?_⟩
      · rw [Nat.cast_succ]; linarith
      · linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((k : ℝ)^2 * k^2 - E f) / δ)
  obtain ⟨g, hg, hm, he, he'⟩ := hiter n
  have hupper : E (P g) ≤ (k : ℝ)^2 * k^2 := bounded_after_cancellation hg hk hd hsize hm
  have hgt := (div_lt_iff₀ hδ).mp hn
  linarith

theorem kernel_div_two (Q : Edge) (k d : ℕ) (f : Edge → ℝ) :
    kernel Q k d (fun E => f E / 2) = fun E => kernel Q k d f E / 2 := by
  funext E
  simp_rw [kernel, div_eq_inv_mul, av_smul]
  ring

theorem sqMean_half (S : Family) (f : Edge → ℝ) :
    sqMean S (fun E => f E / 2) = sqMean S f / 4 := by
  have h : ∀ E, (f E / 2)^2 = (1/4) * (f E)^2 := fun E => by ring
  unfold sqMean
  simp_rw [h, av_smul]
  ring

theorem centered_pairing_lower (hsize : k + k ≤ #Q) (B : Family) (d : ℕ) :
    let S := Q.powersetCard k
    let g := centered S B
    (-((d : ℝ) * (mass S B)^2)) ≤ pairing S g (kernel Q k d g) := by
  let S := Q.powersetCard k
  let β := mass S B
  let I := fun E => if E ∈ B then (1 : ℝ) else 0
  let g := centered S B
  let T := kernel Q k d
  have hn : S.Nonempty := slice_nonempty (by omega)
  have hm : av S (T g) = 0 := by
    rw [show av S (T g) = d * av S g from kernel_mean hsize d g, centered_mean hn B, mul_zero]
  have he : pairing S g (T g) = av S (fun E => I E * T g E) := by
    change av S (fun E => (I E - β) * T g E) = _
    simp_rw [sub_mul, av_sub, av_smul, hm, mul_zero, sub_zero]
  have hl : av S (fun E => (-(d : ℝ) * β) * I E) ≤ av S (fun E => I E * T g E) := by
    apply av_mono
    intro E hE
    have he' := slice_nonempty (show k ≤ #(Q \ E) by rw [complement_size hE]; omega)
    have hnon : 0 ≤ mass ((Q \ E).powersetCard k) B :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hT : T g E = (d : ℝ) * (mass ((Q \ E).powersetCard k) B - β) := by
      dsimp only [T, g, kernel]
      unfold centered
      rw [av_sub, av_indicator, av_const he']
    by_cases h : E ∈ B
    · simp only [I, ite_eq_left h, one_mul, mul_one, hT]
      nlinarith [mul_nonneg (Nat.cast_nonneg d) hnon]
    · simp [I, h]
  rw [av_smul, show av S I = β from av_indicator ..] at hl
  change -((d : ℝ) * β^2) ≤ pairing S g (T g)
  rw [he]
  exact le_trans (by apply le_of_eq; ring) hl

/-- Sparse nonnegative indicators gain another factor from the negative sign
of the first-degree eigenvalue. The estimate is uniform over all events B. -/
theorem sparse_variance_bound (hk : 2 ≤ k) (hd : 1 ≤ d) (hsize : d * k ≤ #Q - k)
    (B : Family) :
    let S := Q.powersetCard k
    let β := mass S B
    sqMean S (kernel Q k d (centered S B)) ≤ (2 / (d : ℝ) + d * β) * β := by
  let S := Q.powersetCard k
  let g := centered S B
  let f := fun E => g E / 2
  let T := kernel Q k d
  let a := (d : ℝ) * hitRatio Q k
  let β := mass S B
  have hl := Nat.le_mul_of_pos_left k hd
  have hq : k + k ≤ #Q := by omega
  have hn : S.Nonempty := slice_nonempty (by omega)
  have hm : av S f = 0 := by
    simp_rw [f, g, div_eq_inv_mul, av_smul, centered_mean hn B, mul_zero]
  have hg : SecondBound Q k f := by
    intro i _ j _ _ A _ u _ v _ _
    dsimp only [grad, f, g, centered]
    split_ifs <;> linarith
  have h := cancelled_contraction hg hk hd hsize hm
  rw [pairing_cancelled] at h
  have h1 : pairing S (T f) (T f) = sqMean S (T g) / 4 := by
    rw [← sqMean_half, show T f = _ from kernel_div_two Q k d g]
    simp only [pairing, sqMean, sq, T]
  have h2 : pairing S f (T f) = (1 / 4) * pairing S g (T g) := by
    rw [pairing, pairing, ← av_smul, show T f = _ from kernel_div_two Q k d g]
    exact av_congr fun _ _ => by dsimp only [f, T]; ring
  have h3 : sqMean S f = β * (1 - β) / 4 := by
    rw [show f = _ from rfl, sqMean_half, indicator_variance hn]
  change (d / 2 : ℝ) * (pairing S (T f) (T f) + a * pairing S f (T f)) ≤ sqMean S f at h
  rw [h1, h2, h3] at h
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h4 : sqMean S (T g) + a * pairing S g (T g) ≤ 2 / (d : ℝ) * β := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith [sq_nonneg β]
  obtain ⟨hlo, hhi⟩ : 0 ≤ a ∧ a ≤ 1 := hitRatio_range hk hd hsize
  have h5 : -((d : ℝ) * β^2) ≤ pairing S g (T g) := centered_pairing_lower hq B d
  have h6 := mul_le_mul_of_nonneg_left h5 hlo
  have h7 := mul_le_mul_of_nonneg_right hhi (mul_nonneg hp.le (sq_nonneg β))
  change sqMean S (T g) ≤ (2 / (d : ℝ) + d * β) * β
  linarith

end

end LargeKT
