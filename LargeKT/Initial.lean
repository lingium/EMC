module

public import LargeKT.Clique
public import Common.Greedy

/-! Restricting a shifted family to the first vertices. -/

@[expose] public section

open Finset

namespace LargeKT

variable {n m r k i : ℕ} {F : Family}

private theorem avoid_one (hs : Shifted F) (hi : i ≤ m) :
    #{A ∈ slice (m + 1) r ∩ F | i ∉ A} ≤ #(slice m r ∩ F) := by
  apply card_le_card_of_injOn (map (Equiv.swap i m).toEmbedding) _ (map_injective _).injOn
  intro A ha
  obtain ⟨ha, hia⟩ := mem_filter.mp ha
  obtain ⟨ha, hf⟩ := mem_inter.mp ha
  obtain ⟨ha, hak⟩ := mem_slice.mp ha
  refine mem_inter.mpr ⟨mem_slice.mpr ⟨?_, by rw [card_map, hak]⟩, ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    have hxi := ne_of_mem_of_not_mem hx hia
    have hxm := mem_range.mp (ha hx)
    simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_def, ite_eq_right hxi, mem_range]
    split <;> omega
  rw [map_eq_image]
  apply hs.image_mem hf _ (Equiv.swap i m).injective.injOn
  intro x hx
  have hxi := ne_of_mem_of_not_mem hx hia
  simp only [Equiv.swap_apply_def, ite_eq_right hxi]
  split <;> omega

theorem Shifted.initial_step (hs : Shifted F) (hr : r ≤ m) :
    density (range (m + 1)) r F ≤ density (range m) r F := by
  let S := slice (m + 1) r ∩ F
  have he : ∑ i ∈ range (m + 1), #{A ∈ S | i ∉ A} = #S * (m + 1 - r) := by
    calc
      _ = ∑ i ∈ range (m + 1), ∑ A ∈ S, if i ∉ A then (1 : ℕ) else 0 := by
        simp only [sum_boole, Nat.cast_id]
      _ = ∑ _A ∈ S, (m + 1 - r) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro A ha
        obtain ⟨hsub, hcard⟩ := mem_slice.mp (mem_inter.mp ha).1
        rw [sum_boole, Nat.cast_id, filter_notMem_eq_sdiff, card_sdiff_of_subset hsub,
          card_range, hcard]
      _ = _ := by simp
  have hl : #S * (m + 1 - r) ≤ #(slice m r ∩ F) * (m + 1) := by
    rw [← he, Nat.mul_comm (#(slice m r ∩ F))]
    exact (sum_le_sum (s := range (m + 1)) (fun i hi =>
        avoid_one (r := r) hs (Nat.le_of_lt_succ (mem_range.mp hi)))).trans_eq (by simp)
  have hc : #S * m.choose r ≤ #(slice m r ∩ F) * (m + 1).choose r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m + 1 - r by omega)
    rw [Nat.mul_assoc _ ((m + 1).choose _), ← Nat.choose_mul_succ_eq]
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (m.choose r) hl
  change mass (slice (m + 1) r) F ≤ mass (slice m r) F
  rw [mass, mass, card_slice, card_slice]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos hr))).mpr
  exact_mod_cast hc

theorem Shifted.initial (hs : Shifted F) (hr : r ≤ m) (hm : m ≤ n) :
    density (range n) r F ≤ density (range m) r F := by
  induction n, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hs.initial_step (hr.trans hn)).trans ih

theorem Shifted.last (hs : Shifted F) (n k : ℕ) : Shifted (lastLink F n k) := by
  intro E he i j hij hi hj
  obtain ⟨he, hf⟩ := mem_filter.mp he
  obtain ⟨he, hc⟩ := mem_slice.mp he
  have hjn := mem_range.mp (he hj)
  have hin := hij.trans hjn
  refine mem_filter.mpr ⟨mem_slice.mpr ⟨insert_subset (mem_range.mpr hin)
    ((erase_subset ..).trans he), ?_⟩, ?_⟩
  · rw [card_insert_of_notMem (fun h => hi (mem_erase.mp h).2), card_erase_of_mem hj]
    have hp := card_pos.mpr (show E.Nonempty from ⟨_, hj⟩)
    omega
  · have h := hs hf hij (by simp [hin.ne, hi]) (mem_insert_of_mem hj)
    rw [erase_insert_of_ne hjn.ne', insert_comm] at h
    exact h

theorem missing_initial (hs : Shifted F) (hk : k ≤ m) (hm : m ≤ n) :
    density (range m) k (slice n k \ F) ≤ density (range n) k (slice n k \ F) := by
  have h (a : ℕ) (hka : k ≤ a) (han : a ≤ n) :
      density (range a) k (slice n k \ F) + density (range a) k F = 1 := by
    change mass (slice a k) _ + mass (slice a k) _ = _
    rw [mass, mass, ← inter_sdiff_assoc, inter_eq_left.mpr (slice_mono han), ← add_div,
      ← Nat.cast_add, card_sdiff_add_card_inter, card_slice, div_self]
    exact (Nat.cast_pos.mpr (Nat.choose_pos hka)).ne'
  linarith [h m hk hm, h n (hk.trans hm) le_rfl, hs.initial hk hm]

end LargeKT
