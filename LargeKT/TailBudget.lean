module

public import LargeKT.Links

/-!
# The link budget for the original heads

Measure tail density outside the `t` original heads. Compare the link losses of
the last few heads by nesting. The lower bound for the star with one fewer head
then forces positive density in the last link or in the tail.
-/

@[expose] public section

open Finset

namespace LargeKT

variable {b : CriticalExample}

private theorem tail_card (b : CriticalExample) :
    #(range b.n \ range b.t) = b.n - b.t := by
  have htn : b.t ≤ b.n := (Nat.le_mul_of_pos_left _ (show 0 < b.k from Nat.lt_of_lt_of_le
    (by decide) b.hk)).trans b.hn
  rw [tail_ground_card (range_mono htn), card_range]

private theorem tail_rank (b : CriticalExample) : b.k ≤ b.n - b.t := by
  have h := Nat.mul_le_mul_left (b.k - 1) b.ht
  simp only [Nat.sub_mul, Nat.one_mul] at h
  have hk := b.hk
  have hn := b.hn
  omega

theorem tail_density_eq (b : CriticalExample) :
    b.tailDensity = density (range b.n \ range b.t) b.k b.F := by
  rw [CriticalExample.tailDensity, density, mass, card_powersetCard, tail_card]

private theorem missing_final_heads {q : ℕ} (hq : q < b.t) :
    (q + 1) * #(missingLink (range b.n \ range b.t) b.k b.F (b.t - q - 1)) ≤
      deficit (range b.n \ range b.t) (range b.t) b.k b.F := by
  let V := range b.n \ range b.t
  let D := fun i => #(missingLink V b.k b.F i)
  have hout (i : ℕ) (hi : i < b.t) : i ∉ V :=
    fun hv => (mem_sdiff.mp hv).2 (mem_range.mpr hi)
  let a := b.t - q - 1
  have hsub : Ico a b.t ⊆ range b.t := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  have ha : a < b.t := by unfold a; omega
  have hcard : #(Ico a b.t) = q + 1 := by rw [Nat.card_Ico]; unfold a; omega
  have hdef : deficit V (range b.t) b.k b.F = ∑ i ∈ range b.t, D i :=
    sum_coe_sort (range b.t) D
  rw [hdef]
  calc
    _ = ∑ _i ∈ Ico a b.t, D a := by rw [sum_const, smul_eq_mul, hcard]
    _ ≤ ∑ i ∈ Ico a b.t, D i := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨hai, hit⟩ := mem_Ico.mp hi
      exact card_le_card (missingLink_mono b.shifted hai (hout _ ha) (hout _ hit))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private theorem tail_choose_le (h : Residual b) :
    (b.n - b.t).choose b.k ≤ b.t * (b.n - b.t).choose (b.k - 1) := by
  have hk := b.hk
  have hn := b.hn
  have hu := h.window.2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b.k by omega)
  have he := Nat.choose_succ_right_eq (b.n - b.t) (b.k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b.k)] at he
  rw [he, Nat.mul_comm b.t, Nat.mul_assoc, Nat.mul_comm b.t]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The total loss of the last `q+1` heads is at least `q+1` times the loss of the strongest
link among them. -/
theorem old_head_loss (h : Residual b) {q : ℕ} (hq : q < b.t) :
    ((q + 1 : ℕ) : ℝ) * density (range b.n \ range b.t) (b.k - 1)
        (missingLink (range b.n \ range b.t) b.k b.F (b.t - q - 1)) ≤
      (b.t : ℝ) * b.tailDensity + 1 := by
  have hk := b.hk
  have ht := b.ht
  have htn := (Nat.le_mul_of_pos_left b.t (by omega : 0 < b.k)).trans b.hn
  have hstar := exact_star_deficit_budget (by omega : 1 ≤ b.k) (by omega : 1 ≤ b.t)
    b.uniform (range_mono htn) (card_range b.t) ((le_max_right ..).trans_lt b.excess)
  let V := range b.n \ range b.t
  let A := #(V.powersetCard b.k ∩ b.F)
  let D := #(missingLink V b.k b.F (b.t - q - 1))
  let C := (b.n - b.t).choose (b.k - 1)
  let T := (b.n - b.t).choose b.k
  have hc : (q + 1) * D ≤ A + C := ((missing_final_heads hq).trans_lt hstar).le
  have hc' : ((q + 1 : ℕ) : ℝ) * D ≤ (A : ℝ) + C := by exact_mod_cast hc
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.choose_pos (tail_rank b))
  have hC : (0 : ℝ) < C :=
    Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le _ _).trans (tail_rank b)))
  have hTC : (T : ℝ) ≤ (b.t : ℝ) * C := by exact_mod_cast tail_choose_le h
  rw [density, mass, link_restrict_missing (Subset.refl _), card_powersetCard, tail_card,
    CriticalExample.tailDensity, ← mul_div_assoc, ← mul_div_assoc]
  change ((q + 1 : ℕ) : ℝ) * D / C ≤ b.t * (A : ℝ) / T + 1
  have hratio : (A : ℝ) / C ≤ b.t * (A : ℝ) / T := by
    rw [div_le_div_iff₀ hC hT]
    exact (mul_le_mul_of_nonneg_left hTC (Nat.cast_nonneg A)).trans_eq (by ring)
  exact (div_le_div_of_nonneg_right hc' hC.le).trans (by rw [add_div, div_self hC.ne']; linarith)


private theorem tail_split_card (V : Edge) (F : Family) (k i : ℕ) :
    #((insert i V).powersetCard k ∩ F) ≤ #(V.powersetCard k ∩ F) + #(pureLink V k F i) := by
  let L := pureLink V k F i
  have hsub : (insert i V).powersetCard k ∩ F ⊆
      (V.powersetCard k ∩ F) ∪ L.image (insert i) := by
    intro E hE
    obtain ⟨hE, hF⟩ := mem_inter.mp hE
    obtain ⟨hs, he⟩ := mem_powersetCard.mp hE
    by_cases hi : i ∈ E
    · refine mem_union_right _ (mem_image.mpr ⟨E.erase i, ?_, insert_erase hi⟩)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, by rwa [insert_erase hi]⟩
      · intro x hx
        obtain ⟨hne, hx⟩ := mem_erase.mp hx
        exact (mem_insert.mp (hs hx)).resolve_left hne
      · rw [card_erase_of_mem hi, he]
    · refine mem_union_left _ (mem_inter.mpr ⟨mem_powersetCard.mpr ⟨?_, he⟩, hF⟩)
      intro x hx
      exact (mem_insert.mp (hs hx)).resolve_left (ne_of_mem_of_not_mem hx hi)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private theorem tail_adjacent_ratio (b : CriticalExample) :
    b.t * (b.n - b.t).choose (b.k - 1) ≤ 2 * (b.n - b.t + 1).choose b.k := by
  have hk := b.hk
  have ht := b.ht
  have hn := b.hn
  have htwice := Nat.mul_le_mul_right b.t hk
  have he := Nat.add_one_mul_choose_eq (b.n - b.t) (b.k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b.k)] at he
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b.k by omega)
  rw [Nat.mul_assoc 2, ← he, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_comm b.t b.k]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Restoring the last original head increases the tail density by at most `2/t` times its
link density. -/
theorem last_head_split (b : CriticalExample) :
    (b.t : ℝ) * mass ((range b.n \ range (b.t - 1)).powersetCard b.k) b.F ≤
      b.t * b.tailDensity + 2 * density (range b.n \ range b.t) (b.k - 1)
        (pureLink (range b.n \ range b.t) b.k b.F (b.t - 1)) := by
  let V := range b.n \ range b.t
  let W := range b.n \ range (b.t - 1)
  let i := b.t - 1
  have hk := b.hk
  have ht := b.ht
  have htn := (Nat.le_mul_of_pos_left b.t (by omega : 0 < b.k)).trans b.hn
  have he : W = insert i V := by
    ext x
    simp only [V, W, i, mem_sdiff, mem_range, mem_insert]
    omega
  have hW : #W = b.n - b.t + 1 := by
    unfold W
    rw [tail_ground_card (range_mono (by omega : b.t - 1 ≤ b.n)), card_range]
    omega
  let A := #(V.powersetCard b.k ∩ b.F)
  let B := #(pureLink V b.k b.F i)
  let C := #(W.powersetCard b.k ∩ b.F)
  let D := (b.n - b.t).choose (b.k - 1)
  let T := (b.n - b.t).choose b.k
  let U := (b.n - b.t + 1).choose b.k
  have hsplit : C ≤ A + B := by unfold C; rw [he]; exact tail_split_card V b.F b.k i
  have hsplit' : (C : ℝ) ≤ (A : ℝ) + B := by exact_mod_cast hsplit
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.choose_pos (tail_rank b))
  have hD : (0 : ℝ) < D :=
    Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le _ _).trans (tail_rank b)))
  have hTU : (T : ℝ) ≤ U := Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.le_succ _))
  have hU := hT.trans_le hTU
  have hDU : (b.t : ℝ) * D ≤ 2 * (U : ℝ) := by exact_mod_cast tail_adjacent_ratio b
  have hnA := Nat.cast_nonneg (α := ℝ) A
  have hnB := Nat.cast_nonneg (α := ℝ) B
  have hfirst : (A : ℝ) / U ≤ (A : ℝ) / T := div_le_div_of_nonneg_left hnA hT hTU
  have hsecond : b.t * ((B : ℝ) / U) ≤ 2 * ((B : ℝ) / D) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hU hD]
    linarith only [mul_le_mul_of_nonneg_left hDU hnB]
  rw [mass, card_powersetCard, hW, CriticalExample.tailDensity,
    density, mass, link_restrict (Subset.refl _), card_powersetCard, tail_card]
  change b.t * ((C : ℝ) / U) ≤ b.t * ((A : ℝ) / T) + 2 * ((B : ℝ) / D)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsplit' hU.le)
    (Nat.cast_nonneg _)).trans ?_
  rw [add_div, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg _)) hsecond

theorem last_head_or_tail (h : Residual b) :
    1 / 10000 ≤ density (range b.n \ range b.t) (b.k - 1)
      (pureLink (range b.n \ range b.t) b.k b.F (b.t - 1)) ∨
    1 / 10000 ≤ (b.t : ℝ) * b.tailDensity := by
  have hk := b.hk
  have htn := (Nat.le_mul_of_pos_left b.t (by omega : 0 < b.k)).trans b.hn
  have hlow := h.starLower (range (b.t - 1)) (range_mono (by omega)) (card_range _)
  by_contra! hbad
  linarith [last_head_split b]

end LargeKT

