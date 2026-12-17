module

public import LargeKT.Tiles

/-! The polynomial mesh has block means comparable to (j+1)^8 uniformly
in the physical population size. -/

@[expose] public section

open Finset

namespace LargeKT.Bridge

noncomputable section

structure MeshScale (M k m : ℕ) (C : ℝ) : Prop where
  population : 4*k ≤ M
  rank : 0 < k
  length : 0 < m
  large : 10 ≤ C
  lower : (C^4)^2 * (m : ℝ)^9 ≤ k
  upper : (k : ℝ) ≤ (C^4)^2 * (2*(m : ℝ))^9

variable {m M k : ℕ} {C : ℝ}

theorem choose_mesh (hM : 4*k ≤ M) (hc : 10 ≤ C) (hk : (C^4)^2 ≤ k) :
    ∃ m, MeshScale M k m C := by
  classical
  have hcp : 1 ≤ (C^4)^2 := one_le_pow₀ (one_le_pow₀ (by linarith))
  have hk1 : 1 ≤ k := by exact_mod_cast hcp.trans hk
  let P := fun i : ℕ => (C^4)^2 * (i : ℝ)^9 ≤ k
  have h1 : P 1 := by simpa [P]
  let m := Nat.findGreatest P k
  have hm : 1 ≤ m := Nat.le_findGreatest hk1 h1
  refine ⟨m, hM, hk1, hm, hc, Nat.findGreatest_spec hk1 h1, ?_⟩
  have hlow : (k:ℝ) < (C^4)^2 * ((↑(m+1 : ℕ)) : ℝ)^9 := by
    by_contra! h
    have hl : (1 : ℝ) ≤ (↑(m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hmk : m+1 ≤ k := by
      have hu := (le_self_pow₀ hl (by decide : (9:ℕ) ≠ 0)).trans
        ((le_mul_of_one_le_left (by positivity) hcp).trans h)
      exact_mod_cast hu
    exact Nat.findGreatest_is_greatest (P := P) (show m < m+1 by omega) hmk h
  apply hlow.le.trans
  gcongr
  exact_mod_cast (show m+1 ≤ 2*m by omega)

namespace MeshScale

variable (h : MeshScale M k m C)
include h

theorem pop_pos : 0 < M := by have := h.population; have := h.rank; omega

theorem rate : 0 < (k:ℝ)/M ∧ (k:ℝ)/M ≤ 1/2 := by
  have := h.rank
  have := h.pop_pos
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact_mod_cast (show k * 2 ≤ M by have := h.population; omega)

theorem scale_bounds (b : Bool) :
    let s := ((k:ℝ)/M) * (half M b : ℝ) / (m : ℝ)^9
    (C^4)^2 / 3 ≤ s ∧ s ≤ 512*(C^4)^2 := by
  intro s
  have hn := h.pop_pos
  have hp : (0:ℝ) < M := Nat.cast_pos.mpr hn
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr h.length
  have hl : (M:ℝ) ≤ 3*(half M b : ℝ) := by
    have := h.rank
    have := h.population
    have := (half_bounds M b).1
    exact_mod_cast (show M ≤ 3*half M b by omega)
  have hh : (half M b : ℝ) ≤ M := Nat.cast_le.mpr (half_bounds M b).2
  have he : (k:ℝ)/M * M = k := div_mul_cancel₀ _ hp.ne'
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < (m:ℝ)^9)).mpr
    linarith [mul_le_mul_of_nonneg_left hl h.rate.1.le, h.lower]
  · apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)^9)).mpr
    linarith [mul_le_mul_of_nonneg_left hh h.rate.1.le, h.upper]

theorem boundary_bounds (b : Bool) (j : ℕ) :
    let s := ((k:ℝ)/M) * (half M b : ℝ) / (m : ℝ)^9
    let v := (boundary M m b j : ℝ) * ((k:ℝ)/M)
    v ≤ s * (j:ℝ)^9 ∧ s * (j:ℝ)^9 ≤ v + 1 := by
  intro s v
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr h.length
  have hlo : (boundary M m b j : ℝ)*(m:ℝ)^9 ≤ half M b * (j:ℝ)^9 := by
    exact_mod_cast (Nat.div_mul_le_self (half M b * j^9) (m^9))
  have hu : half M b * (j:ℝ)^9 ≤ ((boundary M m b j : ℝ) + 1)*(m:ℝ)^9 := by
    have ht := Nat.lt_mul_div_succ (half M b * j^9) (pow_pos h.length 9)
    rw [Nat.mul_comm (m^9)] at ht
    exact_mod_cast ht.le
  have h1 := (le_div_iff₀ (by positivity : 0 < (m:ℝ)^9)).mpr hlo
  have h2 := (div_le_iff₀ (by positivity : 0 < (m:ℝ)^9)).mpr hu
  dsimp only [s, v]
  have hr := h.rate
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right h1 hr.1.le)
    exact le_of_eq (by ring)
  · apply le_trans _ (add_le_add (le_refl _) (hr.2.trans (by norm_num : (1:ℝ)/2 ≤ 1)))
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h2 hr.1.le) |>.trans_eq
      (by ring)

theorem tile_mean (i : Index m) :
    (C^4)^2 * (root i.2.val)^64 / 4 ≤ #(tiles M i) * ((k : ℝ)/M) ∧
      #(tiles M i) * ((k : ℝ)/M) ≤ 10000 * (C^4)^2 * (root i.2.val)^64 := by
  let j := i.2.val
  let s := ((k:ℝ)/M) * (half M i.1 : ℝ) / (m : ℝ)^9
  obtain ⟨h0,h1⟩ := h.boundary_bounds i.1 j
  obtain ⟨h2,h3⟩ := h.boundary_bounds i.1 (j+1)
  obtain ⟨h4,h5⟩ := h.scale_bounds i.1
  have h6 : ((j:ℝ)+1)^8 ≤ ((j:ℝ)+1)^9 - (j:ℝ)^9 := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j) (le_add_of_nonneg_right zero_le_one) 8
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg j)]
  have h7 : ((j:ℝ)+1)^9 - (j:ℝ)^9 ≤ 9*((j:ℝ)+1)^8 := by
    rw [← sub_nonneg]; ring_nf; positivity
  have h8 : 12 ≤ (C^4)^2 * ((j:ℝ)+1)^8 := by
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by simp)))
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) h.large 8
    linarith
  rw [tile_size h.length, Nat.cast_sub (boundary_mono M m _ (Nat.le_succ _)),
    show 64 = 8*8 from rfl, pow_mul, root_pow]
  rw [Nat.cast_add, Nat.cast_one] at h2 h3
  have hnn : (0:ℝ) ≤ s := by unfold s; positivity
  have hp : (0:ℝ) ≤ ((j:ℝ)+1)^8 := by positivity
  constructor
  · linarith only [h0,h3,h8,mul_le_mul_of_nonneg_left h6 hnn, mul_le_mul_of_nonneg_right h4 hp]
  · linarith only [h1,h2,h8,mul_le_mul_of_nonneg_left h7 hnn, mul_le_mul_of_nonneg_right h5 hp]

theorem site_mean (i : Index m) (v : Bool) :
    #((mesh M h.length).site (i,v)) * ((k:ℝ)/M) ≤ 10000 * (C^4)^2 * (root i.2.val)^72 := by
  let g := mesh M h.length
  have hsub : g.site (i,v) ⊆ segment M m i.1 (i.2.val+1) := by
    have he : g.prev i = segment M m i.1 i.2.val := earlier_eq h.length M i
    change (if v then g.prev i ∪ tiles M i else g.prev i) ⊆ _
    rw [he, tiles, union_sdiff_of_subset (seg_mono _ _ _ (Nat.le_succ _))]
    split
    · exact Subset.refl _
    · exact seg_mono M m _ (Nat.le_succ _)
  have hc := card_le_card hsub
  rw [segment, outer_card _ (boundary_le h.length _ _ i.2.isLt)] at hc
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) h.rate.1.le).trans
  apply (h.boundary_bounds i.1 (i.2.val+1)).1.trans
  rw [show 72 = 8*9 from rfl, pow_mul, root_pow, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right ((h.scale_bounds i.1).2.trans
    (by linarith [sq_nonneg (C^4)])) (by positivity)

theorem sqrt_rank (i : Index m) :
    C^4 * root i.2.val ^ 36 ≤ Real.sqrt k := by
  apply (Real.le_sqrt (by have := root_pos i.2.val; positivity) (by positivity)).mpr
  rw [mul_pow, ← pow_mul (root i.2.val), show 36*2 = 8*9 from rfl, pow_mul, root_pow]
  apply le_trans _ h.lower
  gcongr
  exact_mod_cast i.2.isLt

end MeshScale

end

end LargeKT.Bridge
