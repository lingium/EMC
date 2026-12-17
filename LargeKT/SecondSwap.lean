module

public import LargeKT.Gradient

/-! Bounds on second transposition differences for rare-event estimates. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q A : Edge} {i j k r d : ℕ} {f : Edge → ℝ}

def SecondBound (Q : Edge) (k : ℕ) (f : Edge → ℝ) : Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → SwapBound (reduced Q i j) (k - 1) (grad i j f)

theorem SwapBound.reverse (h : SwapBound Q r f) (ha : A ∈ Q.powersetCard r)
    (hi : i ∈ A) (hj : j ∈ Q) (hja : j ∉ A) :
    f (A.map (Equiv.swap i j).toEmbedding) ≤ f A + 1 := by
  have ha' := swap_inside ha hi hj
  have h' := h _ ha' j (by simp [mem_map_equiv, hi]) i
    ((mem_powersetCard.mp ha).1 hi) (by simp [mem_map_equiv, hja])
  have he : (A.map (Equiv.swap i j).toEmbedding).map (Equiv.swap j i).toEmbedding = A := by
    ext x
    simp [mem_map_equiv, Equiv.swap_comm j i]
  rwa [he] at h'

theorem hitRatio_range (hk : 2 ≤ k) (hd : 1 ≤ d) (hsize : d * k ≤ #Q - k) :
    0 ≤ (d : ℝ) * hitRatio Q k ∧ (d : ℝ) * hitRatio Q k ≤ 1 := by
  have h := Nat.le_mul_of_pos_left k hd
  have hp : (0 : ℝ) < (#Q - k : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [hitRatio, ← mul_div_assoc]
  exact ⟨div_nonneg (by positivity) hp.le, (div_le_one hp).mpr (by exact_mod_cast hsize)⟩

theorem SecondBound.step (h : SecondBound Q k f) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hsize : d * k ≤ #Q - k) : SecondBound Q k (cancelled Q k d f) := by
  intro i hi j hj hij A ha u hu v hv hva
  have h₁ := reduced_size hi hj hij hk hd hsize
  have h₂ := Nat.le_mul_of_pos_left k hd
  have hq : 2 * k ≤ #Q := by omega
  have h₃ := (Nat.le_mul_of_pos_left (k - 1) hd).trans h₁
  let R := reduced Q i j
  let g := kernel R (k - 1) d (grad i j f)
  let B := A.map (Equiv.swap u v).toEmbedding
  have hb : B ∈ R.powersetCard (k - 1) := swap_inside ha hu hv
  have hg : SwapBound R (k - 1) g := (h i hi j hj hij).kernel (by omega) h₁
  have hg' : SwapBound R (k - 1) (kernel R (k - 1) 1 g) := by
    simpa using hg.kernel (d := 1) (by omega) (by simpa [R] using h₃)
  have h4 := hg' A ha u hu v hv hva
  have h5 := hg.reverse ha hu hv hva
  rw [grad_cancelled hi hj hij hk hq ha, grad_cancelled hi hj hij hk hq hb]
  let a := (d : ℝ) * hitRatio Q k
  let w := kernel R (k - 1) 1 g
  have hl : (w A - g A) - (w B - g B) ≤ 2 := by
    change w A ≤ w B + 1 at h4
    change g B ≤ g A + 1 at h5
    linarith
  obtain ⟨hlo, hhi⟩ : 0 ≤ a ∧ a ≤ 1 := hitRatio_range hk hd hsize
  change a^2 / 2 * (w A - g A) ≤ a^2 / 2 * (w B - g B) + 1
  have hsq : a^2 ≤ 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg a)]

theorem SecondBound.first (h : SecondBound Q k f) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hsize : d * k ≤ #Q - k) :
    SwapBound Q k (fun E => cancelled Q k d f E / k) := by
  intro X hx i hi j hj hjx
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hx
  have hiq := hs hi
  have hij := ne_of_mem_of_not_mem hi hjx
  let A := X.erase i
  let R := reduced Q i j
  have ha : A ∈ R.powersetCard (k - 1) := by
    refine mem_powersetCard.mpr ⟨?_, by unfold A; rw [card_erase_of_mem hi, hc]⟩
    intro x he
    obtain ⟨hxi, hx'⟩ := mem_erase.mp he
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hx' hjx, mem_erase.mpr ⟨hxi, hs hx'⟩⟩
  have he : X.map (Equiv.swap i j).toEmbedding = insert j A := by
    ext x
    simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def, mem_insert, A, mem_erase]
    split_ifs <;> grind
  have h₁ := reduced_size hiq hj hij hk hd hsize
  have h₂ := Nat.le_mul_of_pos_left k hd
  have hq : 2 * k ≤ #Q := by omega
  have h₃ := (Nat.le_mul_of_pos_left (k - 1) hd).trans h₁
  let g := kernel R (k - 1) d (grad i j f)
  have hg : SwapBound R (k - 1) g := (h i hiq j hj hij).kernel (by omega) h₁
  have hn := slice_nonempty (show k - 1 ≤ #(R \ A) by rw [complement_size ha]; exact h₃)
  have he' : kernel R (k - 1) 1 g A ≤ g A + (k : ℝ) := by
    rw [kernel, one_mul]
    apply le_trans _ (av_const hn (g A + k)).le
    apply av_mono
    intro D hd'
    have hD := powersetCard_mono (sdiff_subset (s := R) (t := A)) hd'
    have hcard : #(D \ A) ≤ k := (card_le_card (sdiff_subset ..)).trans
      ((mem_powersetCard.mp hD).2.le.trans (Nat.sub_le ..))
    exact (hg.path hD ha).trans (add_le_add le_rfl (Nat.cast_le.mpr hcard))
  let a := (d : ℝ) * hitRatio Q k
  obtain ⟨hlo, hhi⟩ : 0 ≤ a ∧ a ≤ 1 := hitRatio_range hk hd hsize
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hb : grad i j (cancelled Q k d f) A ≤ (k : ℝ) := by
    rw [grad_cancelled hiq hj hij hk hq ha]
    change a ^ 2 / 2 * (kernel R (k - 1) 1 g A - g A) ≤ k
    have hsq : a^2 / 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr he') (by positivity)).trans
      (mul_le_of_le_one_left hp.le hsq)
  have hins : insert i A = X := insert_erase hi
  rw [grad, hins, ← he] at hb
  dsimp only
  rw [← sub_le_iff_le_add', ← sub_div, div_le_one hp]
  exact hb

end

end LargeKT
