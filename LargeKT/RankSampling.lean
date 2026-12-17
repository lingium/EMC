module

public import Common.LinearProjection
public import LargeKT.CountLaw

/-! Nested uniform samples obtained from one random permutation. -/

@[expose] public section

open Finset

namespace LargeKT.Bridge

noncomputable section

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

def init (m r : ℕ) := (univ : Finset (Fin m)).filter fun i => i.val < r

def takeSet {m : ℕ} (σ : Perm m) (A : Finset (Fin m)) : Edge :=
  (A.map σ.toEmbedding).image Fin.val

def meanPerm (m : ℕ) (f : Perm m → ℝ) :=
  (∑ σ, f σ) / Fintype.card (Perm m)

variable {m r d : ℕ}

theorem init_card (h : r ≤ m) : #(init m r) = r := by
  have he : (init m r).image Fin.val = range r := by
    ext i
    simp only [mem_image, init, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hi => ⟨⟨i,hi.trans_le h⟩, hi, rfl⟩⟩
  simpa [card_image_of_injective _ Fin.val_injective] using congrArg card he

theorem takeSet_card (σ : Perm m) (A : Finset (Fin m)) : #(takeSet σ A) = #A := by
  rw [takeSet, card_image_of_injective _ Fin.val_injective, card_map]

theorem takeSet_subset (σ : Perm m) (A : Finset (Fin m)) : takeSet σ A ⊆ range m := by
  intro i hi
  obtain ⟨x, _, rfl⟩ := mem_image.mp hi
  exact mem_range.mpr x.isLt

theorem takeSet_mono (σ : Perm m) (h : r ≤ d) : takeSet σ (init m r) ⊆ takeSet σ (init m d) := by
  apply image_mono
  apply map_subset_map.mpr
  exact fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le h⟩

theorem takeSet_sdiff (σ : Perm m) (A B : Finset (Fin m)) :
    takeSet σ (A \ B) = takeSet σ A \ takeSet σ B := by
  rw [takeSet, takeSet, takeSet, map_sdiff, image_sdiff _ _ Fin.val_injective]

theorem perm_mean (A : Finset (Fin m)) (hr : #A = r) (f : Edge → ℝ) :
    meanPerm m (fun σ => f (takeSet σ A)) = av (slice m r) f := by
  classical
  let S := (univ : Finset (Fin m)).powersetCard r
  let g := fun B : Finset (Fin m) => f (B.image Fin.val)
  have hrow (B : Finset (Fin m)) (hb : B ∈ S) :
      ∑ σ : Perm m, g (A.map σ.toEmbedding) = ∑ σ : Perm m, g (B.map σ.toEmbedding) := by
    obtain ⟨τ, rfl⟩ := Equiv.Perm.exists_map_finset_eq A B
      (hr.trans (mem_powersetCard.mp hb).2.symm)
    symm
    simp_rw [map_map]
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => g (A.map σ.toEmbedding))
  have hcol (σ : Perm m) : ∑ B ∈ S, g (B.map σ.toEmbedding) = ∑ B ∈ S, g B := by
    refine sum_bij' (fun B _ => B.map σ.toEmbedding) (fun B _ => B.map σ.symm.toEmbedding)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · simp [S]
    · simp [S]
    · intro B _
      ext
      simp [mem_map_equiv]
    · intro B _
      ext
      simp [mem_map_equiv]
  have hsum : ∑ B ∈ S, g B = ∑ E ∈ slice m r, f E := by
    apply sum_nbij (fun B : Finset (Fin m) => B.image Fin.val)
    · intro B hb
      apply mem_slice.mpr
      constructor
      · intro i hi
        obtain ⟨x, _, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr x.isLt
      · rw [card_image_of_injective _ Fin.val_injective, (mem_powersetCard.mp hb).2]
    · exact (image_injective Fin.val_injective).injOn
    · intro E he
      obtain ⟨hle, hc⟩ := mem_slice.mp he
      have hlt : ∀ x ∈ E, x < m := fun _ h => mem_range.mp (hle h)
      exact ⟨E.attachFin hlt, mem_powersetCard.mpr ⟨subset_univ _, by rw [card_attachFin, hc]⟩,
        image_val_attachFin hlt⟩
    · exact fun _ _ => rfl
  have hpos : r ≤ m := by simpa [hr] using card_le_univ A
  rw [meanPerm, av, card_slice, div_eq_div_iff (Nat.cast_pos.mpr Fintype.card_pos).ne'
    (Nat.cast_pos.mpr (Nat.choose_pos hpos)).ne', mul_comm, mul_comm _ (Fintype.card (Perm m) : ℝ)]
  calc
    _ = ∑ _B ∈ S, ∑ σ : Perm m, g (A.map σ.toEmbedding) := by simp [S, g, takeSet]
    _ = ∑ B ∈ S, ∑ σ : Perm m, g (B.map σ.toEmbedding) := sum_congr rfl hrow
    _ = _ := by rw [sum_comm]; simp_rw [hcol, hsum]; simp

def fluct (m : ℕ) (W E : Edge) : ℝ :=
  (#(E ∩ W) : ℝ) - (#E : ℝ) / m * #W

theorem fluct_sdiff {E D : Edge} (h : D ⊆ E) (m : ℕ) (W : Edge) :
    fluct m W (E \ D) = fluct m W E - fluct m W D := by
  have he : (E \ D) ∩ W = (E ∩ W) \ (D ∩ W) := by
    ext
    simp only [mem_inter, mem_sdiff]
    tauto
  unfold fluct
  rw [he, card_sdiff_of_subset (inter_subset_inter_right h),
    Nat.cast_sub (card_le_card (inter_subset_inter_right h)),
    card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  ring

theorem fluct_second (hd : 2 ≤ d) (hm : 2*d ≤ m) {W : Edge} (hw : W ⊆ range m) :
    sqMean (slice m d) (fluct m W) ≤ (d : ℝ) / m * #W := by
  let f (i : ℕ) := if i ∈ W then (1:ℝ) else 0
  let F := fun E : Edge => ∑ i ∈ E, f i
  let p := (d : ℝ) / m
  let q := ((d : ℝ) - 1) / ((m : ℝ) - 1)
  have hs : ∑ i ∈ range m, f i = (#W:ℝ) := by rw [show f = _ from rfl, sum_boole,
    filter_mem_eq_inter, inter_eq_right.mpr hw]
  have hs' : ∑ i ∈ range m, (f i)^2 = (#W:ℝ) := by
    rw [← hs]
    apply sum_congr rfl
    intro i _
    unfold f
    split <;> norm_num
  have hm' : 2*d ≤ #(range m) := by simpa
  have h0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hp : 0 ≤ p := div_nonneg h0.le (Nat.cast_nonneg _)
  have hq : 0 ≤ q := div_nonneg (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd])
    (by linarith)
  have hqp : q ≤ p := by
    unfold p q
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith [show (d : ℝ) ≤ m by exact_mod_cast (show d ≤ m by omega)]
  have hmean : av (slice m d) F = p * #W := by
    simpa only [card_range, hs] using! linear_form_mean (by omega : 1 ≤ d) (by omega : d ≤ #(range m)) f
  have h2 : av (slice m d) (fun E => F E ^ 2) =
      p*(1-q) * #W + p*q*(#W : ℝ)^2 := by
    simpa only [card_range, hs, hs'] using! linear_form_second hd hm' f
  have heq : sqMean (slice m d) (fluct m W) = av (slice m d)
      (fun E => (F E)^2 - 2 * (p * #W) * F E + (p * #W)^2) := by
    apply av_congr
    intro E he
    have hc := (mem_slice.mp he).2
    have hfe : F E = (#(E ∩ W) : ℝ) := by unfold F f; rw [sum_boole, filter_mem_eq_inter]
    rw [fluct, hc, hfe]
    unfold p
    ring
  have hn : (slice m d).Nonempty := slice_nonempty (by omega : d ≤ #(range m))
  rw [heq, av_add, av_sub, av_const hn, av_smul, h2, hmean]
  change _ ≤ p * #W
  linarith [mul_nonneg (mul_nonneg hp hq) (Nat.cast_nonneg (α := ℝ) #W),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp hp) (sq_nonneg (#W : ℝ))]

end

end LargeKT.Bridge
