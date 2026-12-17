module

public import LargeKT.TileScale

/-! Summable estimates for the errors on the polynomial mesh. -/

@[expose] public section

open Finset

namespace LargeKT.Bridge

noncomputable section

def tolerance {m : ℕ} (C : ℝ) (i : Index m) := C^5 * (root i.2.val)^35

def deviationBudget (C : ℝ) (k : ℕ) := C * Real.sqrt k

variable {m M k : ℕ} {C x μ : ℝ}

private theorem power_le (hc : 1 ≤ C) (hx : 1 ≤ x) {a b c d : ℕ} (h : a ≤ b) (h' : c ≤ d) :
    C^a * x^c ≤ C^b * x^d :=
  mul_le_mul (pow_le_pow_right₀ hc h) (pow_le_pow_right₀ hx h')
    (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

private theorem tolerance_ok (hc : 10 ≤ C) (hx : 1 ≤ x) (hμ : (C^4)^2 * x^64 / 4 ≤ μ) :
    1 ≤ C^5*x^35 ∧ 2*(C^5*x^35) ≤ μ := by
  have h1 : 1 ≤ C := by linarith
  have h2 : 8 ≤ C^3 := by linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hc 3]
  have h3 := power_le h1 hx (by decide : 5 ≤ 5) (by decide : 35 ≤ 64)
  have h4 : 0 ≤ C^5*x^64 := by positivity
  exact ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ hx),
    by linarith [mul_le_mul_of_nonneg_right h2 h4]⟩

private theorem distort_small (hc : 10 ≤ C) (hx : 1 ≤ x)
    (hμ : (C^4)^2 * x^64 / 4 ≤ μ) :
    localError μ (C^5 * x^35) ≤ 44 / C * (1 / x^10) := by
  have h1 : 1 ≤ C := by linarith
  have hc' : 0 < C := by linarith
  have hx' : 0 < x := by linarith
  have hμ' : 0 < (C^4)^2*x^64/4 := by positivity
  have h₁ := one_div_le_one_div_of_le hμ' hμ
  have h₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 6*(C^5*x^35)) hμ' hμ
  have h₃ := div_le_div_of_nonneg_left (by positivity : 0 ≤ (C^5*x^35)^3) (sq_pos_of_pos hμ')
    (pow_le_pow_left₀ hμ'.le hμ 2)
  unfold localError
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  field_simp
  linarith only [power_le h1 hx (by decide : 0 ≤ 7) (by decide : 0 ≤ 54),
    power_le h1 hx (by decide : 5 ≤ 7) (by decide : 35 ≤ 54),
    power_le h1 hx (by decide : 7 ≤ 7) (by decide : 41 ≤ 54)]

private theorem noise_small (hc : 10 ≤ C) (hx : 1 ≤ x)
    (hμ : (C^4)^2*x^64 / 4 ≤ μ) (hμ' : μ ≤ 10000*(C^4)^2*x^64) :
    (μ + 3*μ^2) / (C^5*x^35)^4 ≤ 400000000 / C * (1/x^10) := by
  obtain ⟨h1, h2⟩ := tolerance_ok hc hx hμ
  have hp : 1 ≤ C := by linarith
  have hc' : 0 < C := by linarith
  have hx' : 0 < x := by linarith
  have h₁ : μ + 3*μ^2 ≤ 4*(10000*(C^4)^2*x^64)^2 := by
    nlinarith [pow_le_pow_left₀ (show 0 ≤ μ by linarith) hμ' 2]
  apply (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ (C^5*x^35)^4)).trans
  field_simp
  linarith [show (1 : ℝ) ≤ C^3 * x^2 from
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) (one_le_pow₀ hx)]

namespace MeshScale

variable (h : MeshScale M k m C)
include h

theorem cap (i : Index m) :
    1 ≤ tolerance C i ∧ 2 * tolerance C i ≤ #(tiles M i) * (k / (M:ℝ)) :=
  tolerance_ok h.large (root_ge _) (h.tile_mean i).1

theorem distortion_le (i : Index m) :
    distortion (k/(M:ℝ)) (tiles M) (tolerance C) i ≤ 44 / C * tailWeight i.2.val :=
  distort_small h.large (root_ge _) (h.tile_mean i).1

theorem noise_le (i : Index m) :
    noise (k/(M:ℝ)) (tiles M) (tolerance C) i ≤ 400000000 / C * tailWeight i.2.val :=
  noise_small h.large (root_ge _) (h.tile_mean i).1 (h.tile_mean i).2

theorem deviation_identity (n : ℕ) :
    deviationBudget C k / M * (n : ℝ) =
      C / Real.sqrt k * (n * ((k:ℝ)/M)) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr h.rank
  have hm := h.pop_pos
  unfold deviationBudget
  field_simp
  rw [Real.sq_sqrt hk.le]
  ring

theorem site_loss (q : Index m × Bool) :
    deviationBudget C k / M * #((mesh M h.length).site q) / (tolerance C q.1)^2 ≤
      10000 / C * tailWeight q.1.2.val := by
  have hc : 0 < C := by linarith [h.large]
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr h.rank
  have hx := root_pos q.1.2.val
  rw [h.deviation_identity]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.site_mean q.1 q.2)
    (by positivity : 0 ≤ C / Real.sqrt k)) (sq_nonneg _)).trans
  unfold tolerance tailWeight
  have hpow : root q.1.2.val ^ 12 ≤ Real.sqrt k := by
    apply le_trans _ (h.sqrt_rank q.1)
    exact (pow_le_pow_right₀ (root_ge _) (by decide : 12 ≤ 36)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [h.large])))
  field_simp
  linarith

theorem deviation_pos : 0 < deviationBudget C k := by
  have := h.large
  have := h.rank
  unfold deviationBudget
  positivity

theorem deviation_le : deviationBudget C k ≤ k := by
  have hc := h.large
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.length
  have hl : C ≤ Real.sqrt k := by
    have hp : 1 ≤ C := by linarith
    apply (Real.le_sqrt (by linarith) (Nat.cast_nonneg _)).mpr
    apply le_trans _ h.lower
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hp (by decide : 2 ≤ 4 * 2)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm))
  exact (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt
    (Nat.cast_nonneg _))

omit h in
private theorem mass_sum (d : ℝ) (hd : 0 ≤ d) :
    ∑ i : Index m, d * tailWeight i.2.val ≤ 2*d*massBound := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (weight_sum m) hd]

theorem total_loss (hε : (4 + 10^9 * massBound) / C ≤ 1) :
    let g := mesh M h.length
    (∑ i, distortion (k/(M:ℝ)) g.blocks (tolerance C) i) ≤ 1 ∧
      g.totalLoss k (deviationBudget C k) (tolerance C) ≤ (4 + 10^9 * massBound) / C := by
  intro g
  have hc : 0 < C := by linarith [h.large]
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr h.rank
  have he : ∑ i, distortion (k/(M:ℝ)) g.blocks (tolerance C) i ≤ 2*(44/C)*massBound :=
    (sum_le_sum (fun i _ => h.distortion_le i)).trans (mass_sum _ (by positivity))
  have hn : ∑ i, noise (k/(M:ℝ)) g.blocks (tolerance C) i ≤ 2*(400000000/C)*massBound :=
    (sum_le_sum (fun i _ => h.noise_le i)).trans (mass_sum _ (by positivity))
  have hr : g.rankLoss (deviationBudget C k) (tolerance C) ≤ 4*(10000/C)*massBound := by
    unfold Partition.rankLoss
    apply (sum_le_sum (fun q _ => h.site_loss q)).trans
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_add_distrib]
    have hh := mass_sum (m := m) (10000/C) (by positivity)
    linarith
  have hh : 4 * (k:ℝ) / (deviationBudget C k)^2 ≤ 4 / C := by
    rw [deviationBudget, mul_pow, Real.sq_sqrt hk.le]
    field_simp
    linarith [h.large]
  have hm := massBound_pos
  have hp : 0 < massBound * C⁻¹ := by positivity
  unfold Partition.totalLoss
  simp only [div_eq_mul_inv] at he hn hr hh hε ⊢
  constructor <;> linarith [inv_pos.mpr hc]

end MeshScale

end

end LargeKT.Bridge
