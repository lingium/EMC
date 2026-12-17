module

public import LargeKT.PriceMoments

/-! Transfer of the two price profiles to actual extremal families. -/

@[expose] public section

open Filter Topology Finset

namespace LargeKT

noncomputable section

namespace CriticalExample

def coreSize (b : CriticalExample) := b.k * b.t - 1

def lowRows (b : CriticalExample) (w : ℕ → ℝ) (r : ℝ) : Family :=
  b.F.filter (fun E => rowScore b.coreSize b.t w r E < -(1/2))

def lowMass (b : CriticalExample) (w : ℕ → ℝ) (r : ℝ) :=
  mass (slice b.n b.k) (b.lowRows w r)

def externalRows (b : CriticalExample) := b.F \ slice b.coreSize b.k

def tailRows (b : CriticalExample) := tail b.n b.k (range b.t) b.F

theorem external_subset (b : CriticalExample) : b.externalRows ⊆ b.F := sdiff_subset ..

theorem tail_subset (b : CriticalExample) : b.tailRows ⊆ b.F := inter_subset_right ..

theorem prefix_le (b : CriticalExample) : b.t ≤ b.coreSize := by
  have hn := rank_bounds b.hk b.ht
  have hk := b.hk
  unfold coreSize
  omega

theorem core_le (b : CriticalExample) : b.coreSize ≤ b.n := (Nat.sub_le ..).trans b.hn

theorem rank_le (b : CriticalExample) : b.k ≤ b.coreSize :=
  (Nat.le_add_right ..).trans (rank_bounds b.hk b.ht)

theorem total_pos (b : CriticalExample) : (0 : ℝ) < b.n.choose b.k :=
  Nat.cast_pos.mpr (Nat.choose_pos (b.rank_le.trans b.core_le))

theorem missing_lt_external (b : CriticalExample) :
    #(slice b.coreSize b.k \ b.F) < #b.externalRows := by
  have he := (le_max_left _ _).trans_lt b.excess
  change b.coreSize.choose b.k < #b.F at he
  have h1 := card_sdiff_add_card_inter (slice b.coreSize b.k) b.F
  have h2 := card_sdiff_add_card_inter b.F (slice b.coreSize b.k)
  rw [card_slice, inter_comm] at h1
  unfold externalRows
  omega

end CriticalExample

def stepError (t : ℕ) (w : ℕ → ℝ) (i : ℕ) := w i - if i < t then 1 else 0

variable {b : CriticalExample} {w : ℕ → ℝ} {r : ℝ}

theorem priced_mass_bound (hb : b.Regular) (w : ℕ → ℝ) (r : ℝ) (u : ℕ → ℝ)
    {A : Family} (h : ∀ E ∈ A, -(1/2) ≤ rowScore b.coreSize b.t w r E →
      1/4 ≤ deviation b.coreSize b.t u E) (ha : A ⊆ b.F) :
    mass (slice b.n b.k) A ≤ b.lowMass w r + 64 * priceError b.coreSize b.t u := by
  let B := A \ b.lowRows w r
  let S := slice b.n b.k
  have hu : b.n ≤ b.k * b.t + b.t := by
    have hw := hb.window
    unfold CriticalExample.inWindow at hw
    omega
  have he : mass S B ≤ 64 * priceError b.coreSize b.t u := by
    apply deviation_event b.hk b.ht b.hn hu b.core_le u
    intro E he
    obtain ⟨haE, hlo⟩ := mem_sdiff.mp he
    apply h E haE
    exact le_of_not_gt fun hlt => hlo (mem_filter.mpr ⟨ha haE, hlt⟩)
  apply le_trans _ (add_le_add le_rfl he)
  unfold CriticalExample.lowMass mass
  rw [← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro E he'
  obtain ⟨hS, hA⟩ := mem_inter.mp he'
  by_cases hlo : E ∈ b.lowRows w r
  · exact mem_union_left _ (mem_inter.mpr ⟨hS, hlo⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨hS, mem_sdiff.mpr ⟨hA, hlo⟩⟩)

theorem clique_price_return (hb : b.Regular) (w : ℕ → ℝ) (hr : 3/4 ≤ r) :
    b.cliqueDefect ≤ 2 * (b.lowMass w r + 64 * priceError b.coreSize b.t w) := by
  have he : mass (slice b.n b.k) b.externalRows ≤
      b.lowMass w r + 64 * priceError b.coreSize b.t w := by
    apply priced_mass_bound hb w r w _ b.external_subset
    intro E he hsc
    obtain ⟨he, hout⟩ := mem_sdiff.mp he
    have hne : ¬ E ⊆ range b.coreSize :=
      fun h => hout (mem_slice.mpr ⟨h, (mem_slice.mp (b.uniform he)).2⟩)
    have hp : (1 : ℝ) ≤ #(E \ range b.coreSize) :=
      by exact_mod_cast (card_pos.mpr (sdiff_nonempty.mpr hne))
    change -(1/2) ≤ deviation b.coreSize b.t w E - r * (#(E \ range b.coreSize) : ℝ) at hsc
    nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
  have hc : (0 : ℝ) < clique b.k b.t := Nat.cast_pos.mpr (Nat.choose_pos b.rank_le)
  have hratio : b.n.choose b.k ≤ 2 * clique b.k b.t := by have := hb.cliqueRatio; omega
  rw [mass, inter_eq_right.mpr (b.external_subset.trans b.uniform), card_slice,
    ← mul_div_assoc, CriticalExample.cliqueDefect, div_le_div_iff₀ hc b.total_pos]
  exact_mod_cast ((Nat.mul_le_mul b.missing_lt_external.le hratio).trans_eq (by ac_rfl) :
    #(slice b.coreSize b.k \ b.F) * b.n.choose b.k ≤ 2 * #b.externalRows * clique b.k b.t)

theorem step_deviation_on_tail {E : Edge} (he : E ∈ b.tailRows) (w : ℕ → ℝ) :
    deviation b.coreSize b.t (stepError b.t w) E = deviation b.coreSize b.t w E + 1 := by
  have htail := (mem_powersetCard.mp (mem_inter.mp he).1).1
  have avoid (i) (hi : i ∈ range b.t) : i ∉ E := fun h => (mem_sdiff.mp (htail h)).2 hi
  have hp : (b.t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := b.ht; omega)
  have h1 : ∑ i ∈ range b.coreSize,
      (if i < b.t then (1 : ℝ) else 0) * ((if i ∈ E then 1 else 0) - 1/b.t) = -1 := by
    rw [← sum_subset (range_mono b.prefix_le) (fun i _ hi => by
      simp only [mem_range] at hi
      simp [hi])]
    rw [sum_congr rfl (g := fun _ => -(1 / (b.t : ℝ))) (fun i hi => by
      simp [avoid i hi, mem_range.mp hi])]
    simp [hp]
  unfold deviation stepError
  simp_rw [sub_mul, sum_sub_distrib, h1]
  ring

theorem tail_price_return (hb : b.Regular) (w : ℕ → ℝ) (hr : 0 ≤ r)
    (hratio : b.n.choose b.k ≤ 10 * (b.n - b.t).choose b.k) :
    b.tailDensity ≤ 10 * (b.lowMass w r +
      64 * priceError b.coreSize b.t (stepError b.t w)) := by
  have he : mass (slice b.n b.k) b.tailRows ≤
      b.lowMass w r + 64 * priceError b.coreSize b.t (stepError b.t w) := by
    apply priced_mass_bound hb w r (stepError b.t w) _ b.tail_subset
    intro E hE hsc
    rw [step_deviation_on_tail hE]
    change -(1/2) ≤ deviation b.coreSize b.t w E - r * (#(E \ range b.coreSize) : ℝ) at hsc
    linarith [mul_nonneg hr (Nat.cast_nonneg (α := ℝ) (#(E \ range b.coreSize)))]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 10))
  have hp : (0 : ℝ) < (b.n - b.t).choose b.k := by
    have ht := Nat.choose_pos (b.rank_le.trans b.core_le)
    exact Nat.cast_pos.mpr (by omega)
  rw [mass, inter_eq_right.mpr (b.tail_subset.trans b.uniform), card_slice,
    ← mul_div_assoc, CriticalExample.tailDensity, div_le_div_iff₀ hp b.total_pos]
  exact_mod_cast ((Nat.mul_le_mul_left (#b.tailRows) hratio).trans_eq (by ac_rfl) :
    #b.tailRows * b.n.choose b.k ≤ 10 * #b.tailRows * (b.n - b.t).choose b.k)

theorem ResidualSequence.tail_denominator {b : ℕ → CriticalExample} (hb : ResidualSequence b) :
    ∀ᶠ j in atTop, (b j).n.choose (b j).k ≤
      10 * ((b j).n - (b j).t).choose (b j).k := by
  have hα : 1 - Real.exp (-1) < (4 : ℝ) / 5 := by
    have he := abs_le.mp (Real.exp_bound (x := -1) (n := 7) (by norm_num) (by decide))
    norm_num [sum_range_succ, Nat.factorial] at he
    linarith
  filter_upwards [(critical_limits hb.escapes).2.2.eventually_lt_const hα] with j hj
  have hratio := (div_lt_div_iff₀ (b j).total_pos (by norm_num)).mp hj
  have h5 : star (b j).n (b j).k (b j).t * 5 < 4 * (b j).n.choose (b j).k :=
    by exact_mod_cast hratio
  let m := (b j).n - (b j).t
  let k := (b j).k
  have hn := (b j).hn
  have ht := (hb j).2.2.large
  have hk := (b j).hk
  have hmk : 2 * k ≤ m := by
    have h := Nat.mul_le_mul (show 1 ≤ (b j).k - 1 by omega) (show 2 ≤ (b j).t - 2 by omega)
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_two] at h
    unfold k m
    omega
  have hm : (m+1).choose k ≤ 2 * m.choose k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m+1-k by omega)
    rw [← Nat.choose_mul_succ_eq, Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [star, show (b j).n - ((b j).t - 1) = m+1 by unfold m; omega] at h5
  unfold k m at hm
  unfold m at h5
  omega

end

end LargeKT
