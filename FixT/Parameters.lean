module

public import LargeKT.CriticalLimit
public import Mathlib.Data.Nat.ModEq

/-! The limiting phase transition is strict and occurs before the (t-1)st cut. -/

@[expose] public section

namespace FixT
noncomputable section

def p (t : ℕ) : ℝ := 1 / t
def q (t : ℕ) : ℝ := ((t-1 : ℕ) : ℝ) / t
def x (t : ℕ) : ℝ := 1 - q t ^ (t-1)

variable {t d : ℕ}

theorem probs (ht : 3 ≤ t) : 0 < p t ∧ 0 < q t ∧ p t + q t = 1 := by
  have h : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have h' : (0 : ℝ) < (t-1 : ℕ) := Nat.cast_pos.mpr (by omega)
  unfold p q
  refine ⟨by positivity, by positivity, ?_⟩
  rw [← add_div, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  field_simp
  ring

private theorem strict_bernoulli (y : ℝ) (hy : -1 < y) (hne : y ≠ 0)
    (n : ℕ) (hn : 2 ≤ n) : 1 + n * y < (1 + y) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; nlinarith [sq_pos_of_ne_zero hne]
  | succ n _ ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_lt_mul_of_pos_right ih (show 0 < 1+y by linarith)
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg y)]

theorem phase_bounds (ht : 3 ≤ t) : 1/2 < x t ∧ x t < q t := by
  obtain ⟨hp,hq,h⟩ := probs ht
  have hs : (0 : ℝ) < (t-1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have he : ((t-1 : ℕ) : ℝ) * p t = q t := by unfold p q; ring
  have hl := strict_bernoulli (-p t) (by linarith) (by linarith) (t-1) (by omega)
  rw [show 1 + -p t = q t by linarith, mul_neg, he] at hl
  have hu := strict_bernoulli (1/((t-1 : ℕ) : ℝ)) (by linarith [one_div_pos.mpr hs])
    (by positivity) (t-1) (by omega)
  have hr : 1 + 1 / ((t-1 : ℕ) : ℝ) = (q t)⁻¹ := by
    rw [q, inv_div]
    field_simp
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    ring
  rw [hr, inv_pow, mul_one_div, div_self hs.ne', lt_inv_comm₀ (by norm_num)
    (pow_pos hq _)] at hu
  unfold x
  constructor <;> linarith

/-- Clearing denominators gives an equality whose two sides are 0 and 1 modulo t-1. -/
theorem no_tie (ht : 3 ≤ t) (hd : 1 ≤ d) : q t ^ d ≠ x t := by
  let s := t-1
  have hs : 2 ≤ s := by unfold s; omega
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  intro he
  have hr : ((s:ℝ)^d * (t:ℝ)^s + (s:ℝ)^s * (t:ℝ)^d) = (t:ℝ)^d * (t:ℝ)^s := by
    change ((s : ℝ) / t)^d = 1 - ((s : ℝ) / t)^s at he
    rw [div_pow, div_pow] at he
    field_simp at he
    linarith
  have hn : s^d * t^s + s^s * t^d = t^d * t^s := by exact_mod_cast hr
  have h0 : s ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have h1 : t ≡ 1 [MOD s] := by
    simpa only [show s + 1 = t by unfold s; omega, zero_add] using
      h0.add (Nat.ModEq.refl 1)
  have hm := ((h0.pow d).mul (h1.pow s)).add ((h0.pow s).mul (h1.pow d))
  rw [hn] at hm
  have hbad := ((h1.pow d).mul (h1.pow s)).symm.trans hm
  simp only [zero_pow (by omega : d ≠ 0), zero_pow (by omega : s ≠ 0), one_pow,
    zero_add, mul_one] at hbad
  have := Nat.le_of_dvd (by decide : 0 < 1) (Nat.modEq_zero_iff_dvd.mp hbad)
  omega

/-- A bounded search suffices, without logarithms or a convention for rounding. -/
theorem transition (ht : 3 ≤ t) :
    ∃ d : ℕ, 1 ≤ d ∧ d + 1 ≤ t-1 ∧ x t < q t ^ d ∧ q t ^ (d+1) < x t := by
  classical
  obtain ⟨h1, h2⟩ := phase_bounds ht
  have hend : q t ^ (t-1) < x t := by unfold x at *; linarith
  have ex : ∃ i : ℕ, q t ^ (i+1) < x t :=
    ⟨t-2, by rwa [show t-2+1 = t-1 by omega]⟩
  let d := Nat.find ex
  have hhi : q t ^ (d+1) < x t := Nat.find_spec ex
  have hle : d ≤ t-2 := Nat.find_min' ex (by rwa [show t-2+1 = t-1 by omega])
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun he => by rw [he, zero_add, pow_one] at hhi; linarith
  refine ⟨d,hd,by omega,lt_of_le_of_ne ?_ (no_tie ht hd).symm,hhi⟩
  have h := Nat.find_min ex (show d-1 < d by omega)
  rw [Nat.sub_add_cancel hd] at h
  exact le_of_not_gt h

end
end FixT
