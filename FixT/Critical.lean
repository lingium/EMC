module

public import Common.Reduction
public import Common.Blocks
public import FixT.Parameters

/-! Fixed-codimension limits and the two critical sizes. -/

@[expose] public section

open Finset Filter Topology LargeKT

namespace FixT

/-- Fixed matching size, with the endpoint immediately below the perfect ground included. -/
def Strip (t : ℕ) : Prop :=
  ∃ K : ℕ, 2 ≤ K ∧ ∀ k n : ℕ, K ≤ k → k * t - 1 ≤ n → EMC n k t

def ground (t d k : ℕ) := k*t-1+d

variable {k n t d : ℕ}

/-- For t = 2 the two candidate counts coincide at n = 2k. -/
theorem crossing_two (hk : 2 ≤ k) : Crossing k 2 (k * 2) := by
  have he : LargeKT.star (k * 2) k 2 = clique k 2 := by
    have h := pascal (k * 2 - 1) (show 1 ≤ k by omega)
    rw [Nat.sub_add_cancel (by omega), Nat.choose_symm_of_eq_add
      (show k * 2 - 1 = (k - 1) + k by omega)] at h
    unfold LargeKT.star clique
    rw [show 2 - 1 = (1 : ℕ) by decide]
    omega
  refine ⟨le_rfl, ?_, he.ge⟩
  rw [← he]
  convert star_strict_step hk (le_refl 2) (le_refl (k*2-1)) using 2
  omega

/-- Propagation from the perfect ground also proves the intersecting case. -/
theorem emc_two (hk : 2 ≤ k) (n : ℕ) : EMC n k 2 :=
  two_critical_sizes hk (le_refl 2) (crossing_two hk) (emc_small le_rfl)
    (emc_perfect_ground (by omega) (by decide)) n

theorem strip_two : Strip 2 := ⟨2, le_rfl, fun _ n hk _ => emc_two hk n⟩

theorem ground_ge (_ht : 3 ≤ t) (hd : 1 ≤ d) (k : ℕ) : k*t ≤ ground t d k := by
  unfold ground
  omega

theorem ground_rank (ht : 3 ≤ t) (hd : 1 ≤ d) (k : ℕ) : k ≤ ground t d k :=
  (Nat.le_mul_of_pos_right k (by omega)).trans (ground_ge ht hd k)

/-- Double counting disjoint marked subsets changes a long product to one of length a. -/
theorem avoid_identity (a : ℕ) (hk : k ≤ n) (ha : a ≤ n) :
    ((n-a).choose k : ℝ) / n.choose k = ((n-k).choose a : ℝ) / n.choose a := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk))
    (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero ha))]
  have h : n.choose a * (n-a).choose k = n.choose k * (n-k).choose a := by
    have h1 := Nat.choose_mul (n := n) (k := a+k) (Nat.le_add_right a k)
    have h2 := Nat.choose_mul (n := n) (k := a+k) (Nat.le_add_left k a)
    rw [Nat.add_sub_cancel_left] at h1
    rw [Nat.add_sub_cancel, ← Nat.choose_symm_of_eq_add (show a+k = a+k from rfl)] at h2
    exact h1.symm.trans h2
  rw [mul_comm, mul_comm _ (n.choose k : ℝ)]
  exact_mod_cast h

private theorem cut_ratio (ht : 3 ≤ t) (hd : 1 ≤ d) (i : ℕ) :
    Tendsto (fun k => ((ground t d k - k - i : ℕ) : ℝ) /
      ((ground t d k - i : ℕ) : ℝ)) atTop (𝓝 (q t)) := by
  let c : ℝ := (d:ℝ) - 1 - i
  have hc : Tendsto (fun k : ℕ => c / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ha := ((hc.const_add ((t:ℝ)-1)).div (hc.const_add (t:ℝ)) (by simpa using ht'.ne'))
  rw [add_zero, add_zero] at ha
  rw [q, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  refine ha.congr' ?_
  filter_upwards [eventually_ge_atTop (i+1)] with k hk
  have hkt := Nat.mul_le_mul_left k ht
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp only [ground, Nat.cast_sub (show i ≤ k*t-1+d-k by omega),
    Nat.cast_sub (show i ≤ k*t-1+d by omega), Nat.cast_sub (show k ≤ k*t-1+d by omega),
    Nat.cast_add, Nat.cast_sub (show 1 ≤ k*t by omega), Nat.cast_mul, Nat.cast_one]
  rw [Pi.div_apply, ← mul_div_mul_right _ _ hk']
  congr 1 <;> unfold c <;> field_simp <;> ring

theorem avoid_limit (ht : 3 ≤ t) (hd : 1 ≤ d) (a : ℕ) :
    Tendsto (fun k => ((ground t d k - a).choose k : ℝ) / (ground t d k).choose k)
      atTop (𝓝 (q t ^ a)) := by
  have h := tendsto_finsetProd (a := fun _ => q t) (range a)
    (fun i _ => cut_ratio ht hd i)
  rw [prod_const, card_range] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop a] with k hk
  rw [avoid_identity a (ground_rank ht hd k) (hk.trans (ground_rank ht hd k)),
    choose_ratio_prod]

theorem clique_limit (ht : 3 ≤ t) (hd : 1 ≤ d) :
    Tendsto (fun k => (clique k t : ℝ) / (ground t d k).choose k)
      atTop (𝓝 (q t ^ d)) := by
  simpa only [ground, Nat.add_sub_cancel, clique] using avoid_limit ht hd d

theorem star_limit (ht : 3 ≤ t) (hd : 1 ≤ d) :
    Tendsto (fun k => (LargeKT.star (ground t d k) k t : ℝ) / (ground t d k).choose k)
      atTop (𝓝 (x t)) := by
  refine ((avoid_limit ht hd (t-1)).const_sub 1).congr ?_
  intro k
  have hp := Nat.choose_ne_zero (ground_rank ht hd k)
  rw [LargeKT.star, Nat.cast_sub (Nat.choose_le_choose k (Nat.sub_le ..)), sub_div,
    div_self (Nat.cast_ne_zero.mpr hp)]

theorem clique_dominates (ht : 3 ≤ t) (hd : 1 ≤ d) (h : x t < q t ^ d) :
    ∀ᶠ k in atTop, LargeKT.star (ground t d k) k t < clique k t := by
  filter_upwards [Tendsto.eventually_lt (star_limit ht hd)
    (clique_limit ht hd) h] with k hk
  exact lt_of_not_ge fun h' => hk.not_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr h') (Nat.cast_nonneg _))

theorem star_dominates (ht : 3 ≤ t) (hd : 1 ≤ d) (h : q t ^ d < x t) :
    ∀ᶠ k in atTop, clique k t < LargeKT.star (ground t d k) k t := by
  filter_upwards [Tendsto.eventually_lt (clique_limit ht hd)
    (star_limit ht hd) h] with k hk
  exact lt_of_not_ge fun h' => hk.not_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr h') (Nat.cast_nonneg _))

theorem fixed_crossing (ht : 3 ≤ t) (hd : 1 ≤ d)
    (h₀ : x t < q t ^ d) (h₁ : q t ^ (d+1) < x t) :
    ∀ᶠ k in atTop, Crossing k t (ground t (d+1) k) := by
  filter_upwards [clique_dominates ht hd h₀, star_dominates ht (by omega) h₁] with k hk hl
  exact ⟨ground_ge ht (by omega) k, by simpa only [ground, ← Nat.add_assoc,
    Nat.add_sub_cancel] using hk, hl.le⟩

theorem strip_of_adjacent (ht : 3 ≤ t) (hd : 1 ≤ d)
    (h₀ : x t < q t ^ d) (h₁ : q t ^ (d+1) < x t)
    (hc : ∀ᶠ k in atTop, EMC (ground t d k) k t)
    (hs : ∀ᶠ k in atTop, EMC (ground t (d+1) k) k t) : Strip t := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((fixed_crossing ht hd h₀ h₁).and (hc.and hs))
  refine ⟨max K 2, le_max_right .., ?_⟩
  intro k n hk _
  obtain ⟨h,hc',hs'⟩ := hK k ((le_max_left ..).trans hk)
  apply two_critical_sizes ((le_max_right ..).trans hk) (by omega) h _ hs' n
  simpa only [ground, ← Nat.add_assoc, Nat.add_sub_cancel] using hc'

end FixT
