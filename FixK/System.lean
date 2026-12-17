module

public import FixK.Shift
public import Common.Greedy

/-! A strict counterexample can be chosen with equal row sizes at a crossing. -/

@[expose] public section

open Finset LargeKT

namespace FixK

structure Obstruction (k t : ℕ) where
  n : ℕ
  c : ℕ
  F : Fin t → Family
  hk : 2 ≤ k
  ht : 2 ≤ t
  hn : k*t ≤ n
  cross : Crossing k t c
  side : n = c-1 ∨ n = c
  uniform : ∀ i, F i ⊆ slice n k
  free : ¬ HasRainbow F
  shifted : ∀ i, Shifted (F i)
  size : ∀ i, #(F i) = bound n k t + 1

variable {k t n : ℕ}

theorem obstruction_of_failure (hk : 2 ≤ k) (ht : 2 ≤ t) (h : ¬ Holds n k t) :
    Nonempty (Obstruction k t) := by
  obtain ⟨c, hc⟩ := crossing_exists hk ht
  have hbad : ∃ m, (m = c-1 ∨ m = c) ∧ ¬ Holds m k t := by
    by_contra! he
    exact h (two_critical_sizes hk ht hc (he _ (.inl rfl)) (he _ (.inr rfl)) n)
  obtain ⟨m, hside, hm⟩ := hbad
  have hn : k*t ≤ m := le_of_not_gt fun h' => hm (holds_small (by omega) (by omega))
  unfold Holds at hm
  push Not at hm
  obtain ⟨F, hf, hfree, hsize⟩ := hm
  choose A ha hcard using fun i => exists_subset_card_eq (Nat.succ_le_of_lt (hsize i))
  obtain ⟨G, hg, hgt, hsz, hs⟩ := simultaneous_shift (fun i => (ha i).trans (hf i))
    (fun hx => hfree (hx.mono ha))
  exact ⟨⟨m, c, G, hk, ht, hn, hc, hside, hg, hgt, hs,
    fun i => (hsz i).trans (hcard i)⟩⟩

theorem all_sizes_iff (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (∀ n, k*t ≤ n → Holds n k t) ↔ IsEmpty (Obstruction k t) := by
  constructor
  · intro h
    refine ⟨fun b => ?_⟩
    obtain ⟨i, hi⟩ := h b.n b.hn b.F b.uniform b.free
    rw [b.size] at hi
    omega
  · intro h n _
    exact by_contra fun hn => (obstruction_of_failure hk ht hn).elim h.false

structure System where
  k : ℕ
  t : ℕ
  b : Obstruction k t

namespace System

noncomputable section

def mean (a : System) (v : Fin a.t → ℝ) := (∑ i, v i) / a.t

theorem mean_bound (a : System) (u v : Fin a.t → ℝ) (d : ℝ) (h : ∀ i, u i ≤ v i + d) :
    a.mean u ≤ a.mean v + d := by
  have ht : (0 : ℝ) < a.t := Nat.cast_pos.mpr (by have := a.b.ht; omega)
  have hsum := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold mean
  apply (div_le_div_of_nonneg_right hsum ht.le).trans
  rw [add_div, mul_div_cancel_left₀ _ ht.ne']

def outsideClique (a : System) := a.mean fun i =>
  mass (slice a.b.n a.k) ((a.b.F i) \ LargeKT.slice (a.k*a.t-1) a.k)

def outsideStar (a : System) := a.mean fun i =>
  mass (slice a.b.n a.k) (tail a.b.n a.k (range (a.t-1)) (a.b.F i))

theorem upper_size (a : System) : a.b.n ≤ (a.k+1)*a.t := by
  have hk := a.b.hk
  have ht := a.b.ht
  have hkt := Nat.mul_pos (by omega : 0 < a.k) (by omega : 0 < a.t)
  have he : (a.k*a.t).choose a.k = a.t * (a.k*a.t-1).choose (a.k-1) := by
    rw [Nat.mul_comm a.k, ← Nat.sub_add_cancel (by omega : 1 ≤ a.t), Nat.add_mul, one_mul]
    exact Nat.choose_mul_add (by omega)
  have hpas := pascal (a.k*a.t-1) (by omega : 1 ≤ a.k)
  rw [Nat.sub_add_cancel hkt] at hpas
  have hcl : clique a.k a.t = (a.t-1) * (a.k*a.t-1).choose (a.k-1) := by
    rw [Nat.sub_mul, Nat.one_mul, ← he, hpas, Nat.add_sub_cancel_left, clique]
  have hl (x d : ℕ) :
      x.choose a.k + d * x.choose (a.k-1) ≤ (x+d).choose a.k := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, pascal (x+d) (by omega : 1 ≤ a.k), Nat.succ_mul]
      have := Nat.choose_le_choose (a.k-1) (Nat.le_add_right x d)
      omega
  have hbefore := a.b.cross.before
  have hside := a.b.side
  by_contra! h
  rw [Nat.add_mul, Nat.one_mul] at h
  let x := a.b.c - 1 - (a.t-1)
  have hxl : a.k*a.t-1 ≤ x := by unfold x; omega
  have hx := hl x (a.t-1)
  rw [show x+(a.t-1) = a.b.c-1 by unfold x; omega] at hx
  have hmono := Nat.mul_le_mul_left (a.t-1) (Nat.choose_le_choose (a.k-1) hxl)
  rw [hcl, LargeKT.star] at hbefore
  change (a.b.c-1).choose a.k - x.choose a.k < _ at hbefore
  omega

end
end System
end FixK
