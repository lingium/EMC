module

public import LargeKT.Window

/-! A diagonal choice of cut grids. The mesh and endpoint lengths are fixed
before k and t are taken large. -/

@[expose] public section

open Finset Filter Topology

namespace LargeKT

noncomputable section

namespace CutGrid

variable {H j : ℕ} {b : CriticalExample}

def atScale (hH : 1 ≤ H) (hj : 100 ≤ j) (hk : 4*H + 2 ≤ b.k) (ht : 10 ≤ b.t) :
    CutGrid b.coreSize where
  a := H * b.t
  w := b.t / j + 1
  step := b.t / j^3 + 1
  count := H * j^3
  early := Nat.succ_pos _
  head := (Nat.div_lt_self (by omega : 0 < b.t) (by omega : 1 < j)).trans_le
    (Nat.le_mul_of_pos_left b.t hH)
  positive := Nat.succ_pos _
  cover := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (by positivity)).le
  room := by
    have h := Nat.mul_le_mul_right b.t hk
    rw [Nat.add_mul, Nat.mul_assoc] at h
    unfold CriticalExample.coreSize
    omega

private theorem mesh_fraction {t m : ℕ} (hm : 0 < m) (ht : m ≤ t) :
    ((↑(t / m + 1 : ℕ) : ℝ) / t ≤ 2 / (m : ℝ)) ∧
    (1 / (m : ℝ) * t ≤ (↑(t / m + 1 : ℕ) : ℝ)) := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htp : (0 : ℝ) < t := Nat.cast_pos.mpr (hm.trans_le ht)
  rw [div_le_div_iff₀ htp hp, div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  exact_mod_cast (show (t/m + 1) * m ≤ 2*t ∧ t ≤ (t/m + 1) * m by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self t m
    have := Nat.lt_div_mul_add (a := t) hm
    omega)

theorem scale_room (hH : 1 ≤ H) (hj : 100 ≤ j) (hk : 4*H + 2 ≤ b.k) (ht : 10 ≤ b.t) :
    4*b.k ≤ (atScale hH hj hk ht).middle := by
  have h1 := Nat.mul_le_mul_right b.t hk
  rw [Nat.add_mul, Nat.mul_assoc] at h1
  have h2 := Nat.mul_le_mul_left b.k ht
  change 4*b.k ≤ b.k*b.t - 1 - 2*(H*b.t)
  omega

theorem scale_discard (hH : 1 ≤ H) (hj : 100 ≤ j) (hk : 4*H + 2 ≤ b.k)
    (ht : 10 ≤ b.t) (htj : j ≤ b.t) (hb : b.Regular) :
    let g := atScale hH hj hk ht
    g.omitted ((2*H+2)*j) (1 / j) ≤ 6 / (j : ℝ) := by
  intro g
  have hjp : 0 < j := by omega
  have hw : (g.w : ℝ) / b.t ≤ 2 / j := (mesh_fraction hjp htj).1
  have hroom := g.end_eq
  have hn := hb.window
  unfold CriticalExample.inWindow at hn
  have hn' : b.n - g.middle ≤ (2*H+2)*b.t := by
    change H*b.t + g.middle + H*b.t = b.k*b.t-1 at hroom
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hp : (0 : ℝ) < b.t := Nat.cast_pos.mpr (by omega)
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hjp
  have hr : (0 : ℝ) < ↑((2*H+2)*j : ℕ) := by positivity
  have hfrac : (↑(b.n-g.middle : ℕ) : ℝ) / b.t / ↑((2*H+2)*j : ℕ) ≤ 1 / j := by
    rw [div_le_iff₀ hr, div_le_iff₀ hp, Nat.cast_mul, one_div, ← mul_assoc,
      mul_comm (j : ℝ)⁻¹, inv_mul_cancel_right₀ hj'.ne']
    exact_mod_cast hn'
  unfold omitted
  exact (add_le_add (add_le_add le_rfl hw) hfrac).trans_eq (by ring)

def roundingCost (H j : ℕ) :=
  2 * ((↑(2 * (H*j^3 + 1) : ℕ) : ℝ) + 1) *
    ((↑((2*H+2)*j : ℕ) : ℝ) * (1 + 1 / (1 / (j : ℝ))) +
    2 * |normalQuantile (1 / j)|) + 2

theorem scale_cost (hH : 1 ≤ H) (hj : 100 ≤ j) (hk : 4*H + 2 ≤ b.k)
    (ht : 10 ≤ b.t) (htj : j^3 ≤ b.t) {L : ℝ}
    (hL : 200 * L / Real.sqrt H ≤ 1 / j)
    (hround : roundingCost H j * j ≤ (b.t : ℝ)) :
    let g := atScale hH hj hk ht
    g.budget b.t ((2*H+2)*j) (1/j) L H + 1/j ≤ 10 / (j : ℝ) := by
  intro g
  have ht' : (0 : ℝ) < b.t := Nat.cast_pos.mpr (by omega)
  have hj' : (100 : ℝ) ≤ j := by exact_mod_cast hj
  have hjp : (0 : ℝ) < j := by linarith
  have hcost : roundingCost H j / b.t ≤ 1 / (j : ℝ) := by
    rw [div_le_div_iff₀ ht' hjp, one_mul]
    exact hround
  have hs : (g.step : ℝ)/b.t ≤ 2 / (j:ℝ)^3 := by
    simpa only [Nat.cast_pow] using! (mesh_fraction (by positivity : 0 < j^3) htj).1
  have hmesh : (1 + 1 / (1 / (j:ℝ))) * (g.step / (b.t:ℝ)) ≤ 4 / j := by
    rw [one_div_one_div]
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+(j:ℝ))).trans
    field_simp
    nlinarith
  have hc : Fintype.card g.Cuts = 2 * (H*j^3 + 1) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rfl
  rw [budget, hc]
  rw [roundingCost, add_div] at hcost
  apply le_trans _ (show 1 / (j : ℝ) + 4 / j + 1 / j + 1 / j + 1 / j ≤ 10 / j by
    have h := div_nonneg (by norm_num : (0:ℝ) ≤ 1) hjp.le
    rw [show (4:ℝ) / j = 4 * (1 / j) by ring, show (10:ℝ)/j = 10 * (1 / j) by ring]
    linarith)
  linarith only [hmesh, hcost, hL]

theorem scale_support (hH : 1 ≤ H) (hj : 100 ≤ j) (hk : 4*H + 2 ≤ b.k)
    (ht : 10 ≤ b.t) (hkH : (2*H)^2 * j ≤ b.k) (htH : 2*H*j ≤ b.t)
    (p : Prices b) (hp : #(activeLabels b.coreSize p.w) ≤ 2 * (atScale hH hj hk ht).a) :
    let L := (#(activeLabels b.coreSize p.w) : ℝ) / b.t
    L^2 / b.k ≤ 1/(j : ℝ) ∧ L / b.t ≤ 1/(j : ℝ) := by
  intro L
  have ht' : (0 : ℝ) < b.t := Nat.cast_pos.mpr (by omega)
  have hk' : (0 : ℝ) < b.k := Nat.cast_pos.mpr (by omega)
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hl : L ≤ 2 * (H : ℝ) := by
    rw [show L = _ from rfl, div_le_iff₀ ht', mul_assoc]
    exact_mod_cast hp
  have hl' : 0 ≤ L := div_nonneg (Nat.cast_nonneg _) ht'.le
  constructor
  · rw [div_le_div_iff₀ hk' hj', one_mul]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl' hl 2) hj'.le).trans
    exact_mod_cast hkH
  · rw [div_le_div_iff₀ ht' hj', one_mul]
    apply (mul_le_mul_of_nonneg_right hl hj'.le).trans
    exact_mod_cast htH

end CutGrid

end

end LargeKT
