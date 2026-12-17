module

public import FixK.CliqueFinish

/-!
# Fixed-rank scales for the clique argument

The threshold for full degree is nine tenths of the reference clique.
One twentieth of the clique pays for deletion and augmentation. Integer
rounding in these constants is absorbed by the lower bound on t.
-/

@[expose] public section

open Finset SharpTailMatching.Matching LargeKT

namespace FixK

def reciprocal (k : ℕ) := 40 * k.factorial

def cliqueScale (k : ℕ) :=
  2 + reciprocal k * (k+1)^2 * (k+2)^(k-1) +
    2^(k+2) * denseConstant k (reciprocal k) * (k+1)^k

def cliqueStart (k : ℕ) := cliqueScale k + 8*(k+1) + reciprocal k

variable {k t n : ℕ}

theorem scale_pos (k : ℕ) : 2 ≤ cliqueScale k := by unfold cliqueScale; omega

theorem scale_size (ht : cliqueStart k ≤ t) :
    4*(k+1) ≤ t - t / cliqueScale k ∧ t ≤ 2 * (t - t / cliqueScale k) ∧
    t ≤ 2 * cliqueScale k * (t / cliqueScale k) := by
  have hR := scale_pos k
  have hm := (Nat.mul_le_mul_right (t / cliqueScale k) hR).trans
    (Nat.mul_div_le t (cliqueScale k))
  unfold cliqueStart at ht
  have hlt := Nat.lt_mul_div_succ t (by omega : 0 < cliqueScale k)
  have h1 : 1 ≤ t / cliqueScale k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hle := Nat.le_mul_of_pos_right (cliqueScale k) h1
  rw [Nat.mul_add, Nat.mul_one] at hlt
  rw [Nat.mul_assoc 2 (cliqueScale k)]
  omega

theorem clique_scale_lower (hk : 2 ≤ k) (ht : cliqueStart k ≤ t) :
    40 ≤ clique k t ∧ t^k ≤ reciprocal k * (clique k t / 20) := by
  have hr : 40*k.factorial ≤ t := by unfold cliqueStart reciprocal at ht; omega
  have ht' : 2 ≤ t := by unfold cliqueStart at ht; omega
  have hx : t ≤ k*t - k := by
    have hh := Nat.mul_le_mul (show 1 ≤ k-1 by omega) (show 1 ≤ t-1 by omega)
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul] at hh
    omega
  have hkt : 1 ≤ k*t := Nat.mul_pos (by omega) (by omega)
  have hlow : t^k ≤ k.factorial * clique k t := by
    rw [clique, ← Nat.descFactorial_eq_factorial_mul_choose]
    refine (Nat.pow_le_pow_left ?_ k).trans (Nat.pow_sub_le_descFactorial ..)
    rwa [Nat.sub_add_cancel hkt]
  have h40 : 40 ≤ clique k t := by
    have htlow : t ≤ t^k := Nat.le_self_pow (by omega) _
    rw [Nat.mul_comm] at hr
    exact Nat.le_of_mul_le_mul_left (hr.trans (htlow.trans hlow)) (Nat.factorial_pos k)
  refine ⟨h40, hlow.trans ?_⟩
  rw [reciprocal, Nat.mul_comm 40, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem augmentation_scale (hk : 2 ≤ k) (ht : cliqueStart k ≤ t) (hn : n ≤ (k+1)*t) :
    (k+1)^2 * (t / cliqueScale k) * (n+t)^(k-1) ≤ clique k t / 20 := by
  let m := t / cliqueScale k
  have hr : reciprocal k * (k+1)^2 * (k+2)^(k-1) ≤ cliqueScale k := by
    unfold cliqueScale
    omega
  have hn' : n+t ≤ (k+2)*t := by rw [show (k+2)*t = (k+1)*t+t by ring]; omega
  have hp : 0 < reciprocal k := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_left _ hp
  refine le_trans ?_ (clique_scale_lower hk ht).2
  calc
    _ ≤ reciprocal k * ((k+1)^2 * m * ((k+2)*t)^(k-1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' _))
    _ = (reciprocal k * (k+1)^2 * (k+2)^(k-1)) * m * t^(k-1) := by rw [mul_pow]; ring
    _ ≤ t * t^(k-1) := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right m hr).trans (Nat.mul_div_le _ _))
    _ = t^k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]

theorem deletion_scale (hk : 2 ≤ k) (ht : cliqueStart k ≤ t) :
    9 * clique k t / 10 + clique k t / 20 ≤
      (k*(t - t / cliqueScale k)).choose k := by
  let m := t / cliqueScale k
  have hmt : m ≤ t := Nat.div_le_self _ _
  have hh := choose_difference_upper (k*(t-m)) (k*m) (k-1)
  rw [← Nat.mul_add, Nat.sub_add_cancel hmt, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hh
  have hcost : k*m * (k*t-1).choose (k-1) ≤ clique k t / 20 := by
    have hT : k*t ≤ (k+1)*t := Nat.mul_le_mul_right _ (Nat.le_succ _)
    apply le_trans _ (augmentation_scale hk ht hT)
    refine Nat.mul_le_mul (Nat.mul_le_mul_right m (by nlinarith)) ?_
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hcl : clique k t ≤ (k*t).choose k := Nat.choose_le_choose _ (Nat.sub_le ..)
  change _ ≤ (k*(t-m)).choose k
  omega

theorem completion_scale (ht : cliqueStart k ≤ t) (hn : n ≤ (k+1)*t) {D : ℕ}
    (hd : D ≤ (t / cliqueScale k) * n.choose k) :
    denseConstant k (reciprocal k) * (D + (t / cliqueScale k) * n.choose k) ≤
      (t - t / cliqueScale k)^(k+1) := by
  let m := t / cliqueScale k
  let d := denseConstant k (reciprocal k)
  have hR : 2^(k+2) * d * (k+1)^k ≤ cliqueScale k := Nat.le_add_left _ _
  have hcnt : n.choose k ≤ (k+1)^k*t^k := by
    rw [← mul_pow]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k+1) by positivity)
  calc
    _ ≤ 2^(k+1) * (d * (2 * (m*((k+1)^k*t^k)))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      rw [two_mul]
      exact Nat.add_le_add (hd.trans (Nat.mul_le_mul_left m hcnt)) (Nat.mul_le_mul_left m hcnt)
    _ = (2^(k+2) * d * (k+1)^k) * m * t^k := by ring
    _ ≤ t * t^k := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right m hR).trans (Nat.mul_div_le _ _))
    _ = t^(k+1) := (pow_succ' ..).symm
    _ ≤ (2 * (t-m))^(k+1) := Nat.pow_le_pow_left (scale_size ht).2.1 _
    _ = _ := mul_pow ..

end FixK
