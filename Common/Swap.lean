module

public import Common.SliceAverage

/-! Coupling the uniform disjoint samples at two adjacent points of a slice. -/

@[expose] public section

open Finset

namespace LargeKT

variable {A B Q U : Edge} {i j r s d : ℕ} {f : Edge → ℝ}

def SwapBound (Q : Edge) (r : ℕ) (f : Edge → ℝ) : Prop :=
  ∀ A ∈ Q.powersetCard r, ∀ i ∈ A, ∀ j ∈ Q, j ∉ A →
    f A ≤ f (A.map (Equiv.swap i j).toEmbedding) + 1

theorem ground_swap (hi : i ∈ Q) (hj : j ∈ Q) :
    Q.map (Equiv.swap i j).toEmbedding = Q := by
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> grind

theorem swap_inside (ha : A ∈ Q.powersetCard r) (hi : i ∈ A) (hj : j ∈ Q) :
    A.map (Equiv.swap i j).toEmbedding ∈ Q.powersetCard r := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ha
  exact mem_powersetCard.mpr ⟨(map_subset_map.mpr hs).trans_eq (ground_swap (hs hi) hj),
    by rw [card_map, hc]⟩

theorem SwapBound.path (h : SwapBound Q r f) (ha : A ∈ Q.powersetCard r)
    (hb : B ∈ Q.powersetCard r) : f A ≤ f B + #(A \ B) := by
  generalize hdist : #(A \ B) = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    obtain ⟨hsa, hca⟩ := mem_powersetCard.mp ha
    obtain ⟨hsb, hcb⟩ := mem_powersetCard.mp hb
    by_cases he : A = B
    · subst A
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨i, hi⟩ := sdiff_nonempty.mpr
      (show ¬ A ⊆ B from fun sub => he (eq_of_subset_of_card_le sub (by omega)))
    obtain ⟨j, hj⟩ := sdiff_nonempty.mpr
      (show ¬ B ⊆ A from fun sub => he (eq_of_subset_of_card_le sub (by omega)).symm)
    obtain ⟨hia, hib⟩ := mem_sdiff.mp hi
    obtain ⟨hjb, hja⟩ := mem_sdiff.mp hj
    let C := A.map (Equiv.swap i j).toEmbedding
    have hc : C ∈ Q.powersetCard r := swap_inside ha hia (hsb hjb)
    have hstrict : C \ B ⊂ A \ B := by
      have hiC : i ∉ C := by simp [C, mem_map_equiv, hja]
      refine ssubset_def.mpr ⟨?_, fun sub => hiC (mem_sdiff.mp (sub hi)).1⟩
      intro x hx
      obtain ⟨hxc, hxb⟩ := mem_sdiff.mp hx
      have hxi := ne_of_mem_of_not_mem hxc hiC
      have hxj := (ne_of_mem_of_not_mem hjb hxb).symm
      exact mem_sdiff.mpr ⟨by simpa [C, mem_map_equiv,
        Equiv.swap_apply_of_ne_of_ne hxi hxj] using hxc, hxb⟩
    have lt := (card_lt_card hstrict).trans_eq hdist
    have ih' := ih _ lt hc rfl
    have h1 : f A ≤ f C + 1 := h A ha i hia j (hsb hjb) hja
    have h2 : (#(C \ B) : ℝ) + 1 ≤ n := by exact_mod_cast lt
    linarith

/-- A centered function with unit swap bound has uniformly bounded square mean. -/
theorem SwapBound.bounded (h : SwapBound Q r f) (hmean : av (Q.powersetCard r) f = 0)
    (hr : r ≤ #Q) : sqMean (Q.powersetCard r) f ≤ (r : ℝ) ^ 2 := by
  have hn := slice_nonempty hr
  have hp {A B} (ha : A ∈ Q.powersetCard r) (hb : B ∈ Q.powersetCard r) :
      f A ≤ f B + r := by
    apply (h.path ha hb).trans
    exact add_le_add le_rfl (Nat.cast_le.mpr
      ((card_le_card (sdiff_subset ..)).trans_eq (mem_powersetCard.mp ha).2))
  apply le_trans _ (av_const hn ((r : ℝ) ^ 2)).le
  apply av_mono
  intro A ha
  have hu := av_mono (A := Q.powersetCard r) (f := fun _ => f A)
    (g := fun B => f B + r) (fun _ hb => hp ha hb)
  have hl := av_mono (A := Q.powersetCard r) (f := f)
    (g := fun _ => f A + r) (fun _ hb => hp hb ha)
  rw [av_const hn, av_add, av_const hn, hmean] at hu
  rw [av_const hn, hmean] at hl
  change (f A)^2 ≤ (r : ℝ)^2
  nlinarith [mul_nonneg (sub_nonneg.mpr (show f A ≤ (r : ℝ) by linarith)) hl]

/-- Count all s-sets containing a distinguished point by deleting it. -/
theorem hit_count (hj : j ∈ U) (hs : 1 ≤ s) :
    #{D ∈ U.powersetCard s | j ∈ D} = (#U - 1).choose (s - 1) := by
  suffices #{D ∈ U.powersetCard s | j ∈ D} = #((U.erase j).powersetCard (s - 1)) by
    rwa [card_powersetCard, card_erase_of_mem hj] at this
  refine card_bij' (fun D _ => D.erase j) (fun D _ => insert j D) ?_ ?_ ?_ ?_
  · intro D hd
    obtain ⟨hd, hjd⟩ := mem_filter.mp hd
    obtain ⟨hsub, heq⟩ := mem_powersetCard.mp hd
    exact mem_powersetCard.mpr ⟨erase_subset_erase j hsub, by rw [card_erase_of_mem hjd, heq]⟩
  · intro D hd
    obtain ⟨hd, hc⟩ := mem_powersetCard.mp hd
    have hjd : j ∉ D := fun h => notMem_erase _ _ (hd h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hj (hd.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hjd, hc, Nat.sub_add_cancel hs]⟩, mem_insert_self ..⟩
  · exact fun D hd => insert_erase (mem_filter.mp hd).2
  · exact fun D hd => erase_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp hd).1 h))

theorem scaled_hit_bound (hj : j ∈ U) (hs : 1 ≤ s) (hsize : d * s ≤ #U) :
    (d : ℝ) * av (U.powersetCard s) (fun D => if j ∈ D then 1 else 0) ≤ 1 := by
  have hU := card_pos.mpr (show U.Nonempty from ⟨j, hj⟩)
  have h := Nat.add_one_mul_choose_eq (#U - 1) (s - 1)
  rw [Nat.sub_add_cancel hU, Nat.sub_add_cancel hs] at h
  have he : d * (#U - 1).choose (s - 1) ≤ (#U).choose s := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [← h, mul_right_comm]
    exact Nat.mul_le_mul_right _ hsize
  rw [av, sum_boole, hit_count hj hs, card_powersetCard, ← mul_div_assoc]
  exact div_le_one_of_le₀ (by exact_mod_cast he) (Nat.cast_nonneg _)

/-- The swap only affects blocks containing the new vertex. Its probability is
s / (|Q| - r). This is the local coupling estimate. -/
theorem SwapBound.kernel (h : SwapBound Q s f) (hs : 1 ≤ s)
    (hsize : d * s ≤ #Q - r) : SwapBound Q r (LargeKT.kernel Q s d f) := by
  intro A ha i hi j hj hj'
  have hsub := (mem_powersetCard.mp ha).1
  have hq := hsub hi
  let e := (Equiv.swap i j).toEmbedding
  let S := (Q \ A).powersetCard s
  have hmap : (Q \ A.map e).powersetCard s = S.map (mapEmbedding e).toEmbedding := by
    have he : Q.map e = Q := ground_swap hq hj
    unfold S
    rw [← powersetCard_map, map_sdiff, he]
  have hav : av ((Q \ A.map e).powersetCard s) f = av S (fun D => f (D.map e)) := by
    rw [hmap, av, av, card_map, sum_map]
    rfl
  let hit : Edge → ℝ := fun D => if j ∈ D then 1 else 0
  have he : av S f ≤ av S (fun D => f (D.map e) + hit D) := by
    apply av_mono
    intro D hd
    have hu := (mem_powersetCard.mp hd).1
    have hiD : i ∉ D := fun hi' => (mem_sdiff.mp (hu hi')).2 hi
    by_cases hjD : j ∈ D
    · have hd' := powersetCard_mono (sdiff_subset (s := Q) (t := A)) hd
      have h' := h D hd' j hjD i hq hiD
      rw [Equiv.swap_comm] at h'
      simpa only [hit, ite_eq_left hjD, e] using h'
    · have hfix : D.map e = D := by
        ext x
        simp only [e, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
        split_ifs <;> grind
      simp [hit, hjD, hfix]
  have hhit : (d : ℝ) * av S hit ≤ 1 := scaled_hit_bound
    (mem_sdiff.mpr ⟨hj, hj'⟩) hs (by rwa [complement_size ha])
  rw [av_add] at he
  change (d : ℝ) * av S f ≤ d * av ((Q \ A.map e).powersetCard s) f + 1
  rw [hav]
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d)).trans
  rw [mul_add]
  exact add_le_add le_rfl hhit

end LargeKT
