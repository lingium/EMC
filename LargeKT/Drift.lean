module

public import LargeKT.TileLoss

/-! Opposite deterministic shifts on the two halves cancel exactly at the
right endpoint. The first J blocks are covered by a constant allowance. -/

@[expose] public section

open Finset

namespace LargeKT.Bridge

noncomputable section

variable {M k m J : ℕ} {C : ℝ}

def increment (C : ℝ) (J j : ℕ) :=
  10^7 * C^5 * (if J ≤ j then root j^27 else 0)

def adjustment (g : Partition M (Index m)) (k : ℕ) (C : ℝ) (J : ℕ) :
    EuclideanSpace ℝ (Index m) :=
  WithLp.toLp 2 (fun i => g.sign i * increment C J i.2.val / g.sigma k i)

def allowance (C : ℝ) (J : ℕ) := 10^5 * C^5 * root J^35

namespace MeshScale

variable (h : MeshScale M k m C)
include h

theorem earlier_cost (i : Index m) :
    (#((mesh M h.length).prev i) : ℝ) / M * Fintype.card (Index m) ≤
      20000 * (root i.2.val)^8 := by
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr h.pop_pos
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr h.rank
  have hl : (0:ℝ) < m := Nat.cast_pos.mpr h.length
  have hx := root_pos i.2.val
  let x := root i.2.val
  let P := (#((mesh M h.length).prev i) : ℝ)
  have hp : P * ((k:ℝ)/M) ≤ 10000*(C^4)^2*x^72 := h.site_mean i false
  have hxm : x^8 ≤ (m:ℝ) := by rw [show x = root i.2.val from rfl, root_pow]; exact_mod_cast i.2.isLt
  have hpow : x^64 ≤ (m:ℝ)^8 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ x^8) hxm 8
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  change P / M * (2*(m:ℝ)) ≤ 20000*x^8
  apply (mul_le_mul_iff_right₀ hk).mp
  have h1 := mul_le_mul_of_nonneg_right hp hl.le
  have h2 := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (C^4)^2 * x^8 * m)
  have h3 := mul_le_mul_of_nonneg_right h.lower (by positivity : 0 ≤ x^8)
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith only [h1,h2,h3]

theorem rank_cost (i : Index m) :
    deviationBudget C k / M * #(tiles M i) ≤ 10000 * tolerance C i := by
  have hc : 0 < C := by linarith [h.large]
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr h.rank
  have hx := root_pos i.2.val
  rw [h.deviation_identity]
  apply (mul_le_mul_of_nonneg_left (h.tile_mean i).2 (by positivity : 0 ≤ C / Real.sqrt k)).trans
  unfold tolerance
  have hle := (pow_le_pow_right₀ (root_ge i.2.val) (by decide : 29 ≤ 36))
  have hh := (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C^4)).trans (h.sqrt_rank i)
  field_simp
  linarith

theorem full_error (i : Index m) :
    (mesh M h.length).error (deviationBudget C k) (tolerance C) i ≤
      10^5 * tolerance C i := by
  have hx := root_ge i.2.val
  have hp : 1 ≤ C := by linarith [h.large]
  have h1 : (root i.2.val)^8 ≤ tolerance C i :=
    (pow_le_pow_right₀ hx (by decide : 8 ≤ 35)).trans (le_mul_of_one_le_left
      (pow_nonneg (root_pos _).le _) (one_le_pow₀ hp))
  have h2 : (#((mesh M h.length).prior i) : ℝ) ≤ root i.2.val ^ 8 := by
    change (#(earlier i) : ℝ) ≤ _
    rw [earlier_card, root_pow]
    linarith
  have h3 : deviationBudget C k / M * #((mesh M h.length).blocks i) ≤
      10000 * tolerance C i := h.rank_cost i
  rw [Partition.error]
  linarith [h.earlier_cost i, (h.cap i).1]

theorem sigma_lower (i : Index m) :
    C^4 * root i.2.val ^ 32 / 4 ≤ (mesh M h.length).sigma k i := by
  have hx := root_pos i.2.val
  unfold Partition.sigma
  apply (Real.le_sqrt (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h.rate.1.le)
    (by linarith [h.rate.2]))).mpr
  apply le_trans _ (mul_le_mul (h.tile_mean i).1
    (show (1:ℝ)/2 ≤ 1 - k/(M:ℝ) by linarith [h.rate.2]) (by norm_num) (by positivity))
  linarith [show 0 ≤ C^8 * root i.2.val ^ 64 by positivity]

theorem sigma_pos (i : Index m) : 0 < (mesh M h.length).sigma k i := by
  have hx := root_pos i.2.val
  have hc : 0 < C := by linarith [h.large]
  exact (show 0 < C^4 * root i.2.val ^ 32 / 4 by positivity).trans_le (h.sigma_lower i)

theorem component (i : Index m) (J : ℕ) :
    let g := mesh M h.length
    g.sigma k i * adjustment g k C J i = g.sign i * increment C J i.2.val :=
  mul_div_cancel₀ _ (h.sigma_pos i).ne'

theorem adjustment_site (i : Index m) (J : ℕ) :
    let g := mesh M h.length
    g.atBlock k i (adjustment g k C J) = ∑ j ∈ range i.2.val, increment C J j := by
  intro g
  let z := adjustment g k C J
  have hp (S : Finset (Index m)) :
      g.partialSum k S z = ∑ j ∈ S, g.sign j * increment C J j.2.val := by
    exact (g.partial_apply k S z.ofLp).trans (sum_congr rfl fun j _ => h.component j J)
  have hzero : g.partialSum k univ z = 0 := by
    rw [hp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [Partition.sign, g, mesh, sum_neg_distrib]
  have hprev : g.partialSum k (g.prior i) z = g.sign i * ∑ j ∈ range i.2.val, increment C J j := by
    rw [hp, mul_sum]
    change ∑ j ∈ earlier i, g.sign j * increment C J j.2.val = _
    rw [earlier_sum i]
    refine sum_congr rfl fun j hj => ?_
    have hle : j ≤ m-1 := by have := mem_range.mp hj; omega
    simp only [Partition.sign, g, mesh, min_eq_left hle]
  rw [Partition.atBlock, smul_apply, sub_apply, smul_apply, hzero, hprev, smul_zero, sub_zero,
    smul_eq_mul, ← mul_assoc]
  have he : g.sign i * g.sign i = 1 := by unfold Partition.sign; split <;> norm_num
  rw [he, one_mul]

theorem error_covered (i : Index m) (J : ℕ) :
    let g := mesh M h.length
    g.error (deviationBudget C k) (tolerance C) i ≤
      g.atBlock k i (adjustment g k C J) + 20 * allowance C J := by
  intro g
  apply (h.full_error i).trans
  rw [h.adjustment_site i J]
  unfold increment tolerance allowance
  rw [← mul_sum]
  have hh := h.large
  have hx := root_pos J
  have h1 := mul_le_mul_of_nonneg_left (drift_sum i.2.val J) (by positivity : 0 ≤ C^5)
  have h2 : 0 ≤ C^5 * ∑ j ∈ range i.2.val, (if J ≤ j then root j^27 else 0) := by
    apply mul_nonneg (by positivity)
    apply sum_nonneg
    intro j _
    split
    · exact pow_nonneg (root_pos _).le _
    · exact le_rfl
  linarith [show 0 ≤ C^5 * root J^35 by positivity]

theorem adjustment_component (i : Index m) (J : ℕ) :
    let g := mesh M h.length
    ‖adjustment g k C J i‖^2 ≤ (4 * 10^7 * C)^2 *
      (if J ≤ i.2.val then tailWeight i.2.val else 0) := by
  intro g
  have hs : |g.sign i| = 1 := by unfold Partition.sign; split <;> norm_num
  have hc : 0 < C := by linarith [h.large]
  have hx := root_pos i.2.val
  change ‖g.sign i * increment C J i.2.val / g.sigma k i‖^2 ≤ _
  rw [Real.norm_eq_abs, abs_div, abs_mul, hs, one_mul, abs_of_pos (h.sigma_pos i)]
  unfold increment
  split
  · rw [abs_of_nonneg (by positivity)]
    have hl := div_le_div_of_nonneg_left (by positivity : 0 ≤ 10^7*C^5 * root i.2.val^27)
      (by positivity) (h.sigma_lower i)
    apply (pow_le_pow_left₀ (by have := h.sigma_pos i; positivity) hl 2).trans
    unfold tailWeight
    field_simp
    norm_num
  · simp

theorem adjustment_norm {ε : ℝ} (he : 0 < ε)
    (ht : ∑ i : Fin m, (if J ≤ i.val then tailWeight i.val else 0) ≤
      ε^2 / (2 * (4 * 10^7 * C)^2)) : ‖adjustment (mesh M h.length) k C J‖ ≤ ε := by
  have hc : 0 < C := by linarith [h.large]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨he.le, ?_⟩
  apply (sum_le_sum fun i _ => h.adjustment_component i J).trans
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [← mul_sum]
  rw [le_div_iff₀ (by positivity)] at ht
  linarith

end MeshScale

end

end LargeKT.Bridge
