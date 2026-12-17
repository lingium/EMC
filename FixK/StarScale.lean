module

public import FixK.StarRows

/-! Fixed-rank constants for tail extraction and completion. -/

@[expose] public section

open Finset LargeKT SharpTailMatching.Matching

namespace FixK.Star

def denom (k : ℕ) := 4*(k+1)*(k-1).factorial + 2^(k+1)*(k+1)
def scale (k P : ℕ) := 8*(k+1) + 4*(k+1)*P + 2*(k+1)*(k+2)^(k-1)*denom k

theorem denom_pos (k : ℕ) : 0 < denom k := by unfold denom; positivity
theorem scale_pos (k P : ℕ) : 0 < scale k P := by unfold scale; positivity

variable {k P t n : ℕ}

theorem large (ht : scale k P + denom k ≤ t) :
    0 < t / scale k P ∧ 8*(k+1)*(t / scale k P) ≤ t ∧ 4*(k+1) ≤ t ∧
      t ≤ 2*scale k P*(t / scale k P) := by
  have hp := scale_pos k P
  have hs : 8*(k+1) ≤ scale k P := by unfold scale; omega
  have h1 : 1 ≤ t / scale k P := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hle := Nat.le_mul_of_pos_right (scale k P) h1
  have hlt := Nat.lt_mul_div_succ t hp
  rw [Nat.mul_add, Nat.mul_one] at hlt
  refine ⟨h1,(Nat.mul_le_mul_right _ hs).trans (Nat.mul_div_le ..),by omega,?_⟩
  rw [Nat.mul_assoc]
  omega

theorem space (hk : 2 ≤ k) (ht : 2 ≤ t) (hp : 0 < P) (h : t ≤ P*(n-k*t))
    (hn : k*t ≤ n) :
    (k-1)*t + 4*(k+1)*(t / scale k P) ≤ n-(t-1) := by
  have hle : 4*(k+1)*P ≤ scale k P := by unfold scale; omega
  have hi : 4*(k+1)*(t / scale k P) ≤ n-k*t := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← Nat.mul_assoc, Nat.mul_comm P]
    exact ((Nat.mul_le_mul_right _ hle).trans (Nat.mul_div_le ..)).trans h
  rw [Nat.sub_mul,Nat.one_mul]
  have := Nat.le_mul_of_pos_left t (show 0 < k by omega)
  omega

theorem lower (hk : 2 ≤ k) (ht : scale k P + denom k ≤ t) :
    0 < t^k / denom k ∧ t^k ≤ 2*denom k*(t^k / denom k) := by
  have hp := denom_pos k
  have hl := Nat.le_self_pow (by omega : k ≠ 0) t
  have h1 : 1 ≤ t^k / denom k := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hle := Nat.le_mul_of_pos_right (denom k) h1
  have hlt := Nat.lt_mul_div_succ (t^k) hp
  rw [Nat.mul_add,Nat.mul_one] at hlt
  rw [Nat.mul_assoc]
  exact ⟨h1,by omega⟩

theorem link_scale (hk : 2 ≤ k) (ht : 2 ≤ t) (hn : k*t ≤ n) :
    4*(k+1)*(t^k / denom k) ≤ t * (n-(t-1)).choose (k-1) := by
  have hsize : t ≤ n-(t-1)+1-(k-1) := by
    have hs := Nat.le_mul_of_pos_right (k-2) (show 0 < t by omega)
    have ht2 := Nat.mul_le_mul_right t hk
    rw [Nat.sub_mul] at hs
    omega
  have hc : t^(k-1) ≤ (k-1).factorial * (n-(t-1)).choose (k-1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left hsize _).trans (Nat.pow_sub_le_descFactorial ..)
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (k-1))
  rw [← Nat.mul_assoc, Nat.mul_comm (k-1).factorial, Nat.mul_left_comm (k-1).factorial t]
  have hd : 4*(k+1)*(k-1).factorial ≤ denom k := Nat.le_add_right ..
  apply ((Nat.mul_le_mul_right _ hd).trans (Nat.mul_div_le ..)).trans
  rw [show t^k = t*t^(k-1) by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  exact Nat.mul_le_mul_left _ hc

theorem room (hk : 2 ≤ k) (hn : n ≤ (k+1)*t) :
    (k+1)*(2*(t / scale k P))*(n+t)^(k-1) ≤ t^k / denom k := by
  let m := t / scale k P
  have hle : 2*(k+1)*(k+2)^(k-1)*denom k ≤ scale k P := by unfold scale; omega
  have hn' : n+t ≤ (k+2)*t := by rw [show (k+2)*t = (k+1)*t+t by ring]; omega
  apply (Nat.le_div_iff_mul_le (denom_pos k)).mpr
  calc
    _ ≤ (k+1)*(2*m)*((k+2)*t)^(k-1)*denom k := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' _))
    _ = (2*(k+1)*(k+2)^(k-1)*denom k)*m*t^(k-1) := by rw [mul_pow]; ring
    _ ≤ t*t^(k-1) := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ hle).trans (Nat.mul_div_le ..))
    _ = t^k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]

theorem grid (ht : scale k P + denom k ≤ t) :
    (k+1)*(t^k / denom k) < (t-2*(t / scale k P)-1).descFactorial k := by
  obtain ⟨_,hs,hk,_⟩ := large ht
  have hm : 8*(t / scale k P) ≤ t := (Nat.mul_le_mul_right _
    (by omega : 8 ≤ 8*(k+1))).trans hs
  have hle : 2^(k+1)*(k+1) ≤ denom k := Nat.le_add_left ..
  have hb := (Nat.mul_le_mul_right (t^k / denom k) hle).trans (Nat.mul_div_le ..)
  rw [pow_succ',Nat.mul_assoc,Nat.mul_assoc] at hb
  have hp : 0 < t^k := pow_pos (by omega) _
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^k))
  apply lt_of_lt_of_le (show 2^k*((k+1)*(t^k / denom k)) < t^k by omega)
  apply le_trans (Nat.pow_le_pow_left
    (show t ≤ 2*(t-2*(t / scale k P)-1+1-k) by omega) k)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)

end FixK.Star
