module

public import FixT.Maximal
public import FixT.Transfer
public import LargeKT.RankCoupling

/-! Two scales of prefix discrepancies of the changed coordinates. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT
noncomputable section
variable {n l r a b u v B : ℕ} {W E : Edge}

def back (n i : ℕ) := range n \ range (n-i)

theorem back_mono (n : ℕ) : Monotone (back n) :=
  fun _ _ h => sdiff_subset_sdiff (Subset.refl _) (range_mono (Nat.sub_le_sub_left h _))

theorem back_card (h : r ≤ n) : #(back n r) = r := by
  rw [back, card_sdiff_of_subset (range_mono (Nat.sub_le ..)), card_range, card_range]
  omega

theorem back_fluct (hn : 0 < n) (he : E ⊆ range n) (hr : r ≤ n) :
    fluct n (back n (n-r)) E = -fluct n (range r) E := by
  have hi : E ∩ back n (n-r) = E \ range r := by
    rw [back, Nat.sub_sub_self hr, ← inter_sdiff_assoc, inter_eq_left.mpr he]
  have hc := card_sdiff_add_card_inter E (range r)
  have hcr : (#(E \ range r) : ℝ) + #(E ∩ range r) = #E := by exact_mod_cast hc
  rw [fluct, fluct, hi, back_card (Nat.sub_le ..), Nat.cast_sub hr, card_range,
    mul_sub, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  linarith

theorem hit_bound (_hn : 0 < n) (hl : 2*l ≤ n) (hw : W ⊆ range n) :
    av (LargeKT.slice n l) (fun E => flag (¬ Disjoint E W)) ≤ (l:ℝ) / n * #W := by
  by_cases hp : 1 ≤ l
  · let f (i : ℕ) := if i ∈ W then (1:ℝ) else 0
    have hc (E : Edge) : ∑ i ∈ E, f i = (#(E ∩ W) : ℝ) := by
      rw [show f = _ from rfl, sum_boole, filter_mem_eq_inter]
    have hm := linear_form_mean (Q := range n) hp (by rw [card_range]; omega) f
    rw [card_range, hc, inter_eq_right.mpr hw] at hm
    refine le_trans (av_mono ?_) hm.le
    intro Y _
    rw [hc]
    by_cases h : Disjoint Y W
    · rw [flag_not _ (not_not.mpr h)]; positivity
    rw [flag_of _ h]
    exact_mod_cast card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
  · have hz : l = 0 := by omega
    subst l
    simp [LargeKT.slice, av, flag]

def BadCut (n b : ℕ) (z : ℝ) (E : Edge) :=
  ∃ r ≤ n, min r (n-r) ≤ b ∧ z < |fluct n (range r) E|

theorem cut_bound (hn : 0 < n) (hl : 2*l ≤ n) (hb : 2*b ≤ n) {z : ℝ} (hz : 1 ≤ z) :
    av (LargeKT.slice n l) (fun E => flag (BadCut n b z E)) ≤
      8 * ((l:ℝ) / n * b) / z^2 := by
  have hf := slice_maximal (b := b) (W := range) hn hl hz (fun _ _ h => range_mono h)
    (range_mono (by omega)) (by rwa [card_range])
  have hg := slice_maximal (b := b) hn hl hz (back_mono n) (sdiff_subset ..)
    (by rwa [back_card (by omega)])
  rw [card_range] at hf
  rw [back_card (by omega)] at hg
  have h := add_le_add hf hg
  rw [← av_add] at h
  refine le_trans (av_mono ?_) (h.trans (by exact le_of_eq (by ring)))
  intro Y hY
  by_cases hy : BadCut n b z Y
  · rw [flag_of _ hy]
    obtain ⟨i,hi,hm,hz'⟩ := hy
    rcases min_le_iff.mp hm with h₁ | h₂
    · exact le_add_of_le_of_nonneg (flag_of _ ⟨i,h₁,hz'⟩).ge (flag_nonneg _)
    · refine le_add_of_nonneg_of_le (flag_nonneg _) (flag_of _ ⟨n-i,h₂,?_⟩).ge
      rwa [back_fluct hn (mem_slice.mp hY).1 hi, abs_neg]
  · rw [flag_not _ hy]
    exact add_nonneg (flag_nonneg _) (flag_nonneg _)

def Regular (n a b u v : ℕ) (D : Edge) : Prop :=
  Disjoint D (range (2*a)) ∧ Disjoint D (back n (2*a)) ∧
  ¬ BadCut n (2*b) u D ∧ ¬ BadCut n (n/2) v D

def changeError (n a b u v B : ℕ) : ℝ :=
  4*(B:ℝ)/n*a + 16*((B:ℝ)/n*b)/u^2 + 8*(B:ℝ)/v^2

theorem regular_bound (hn : 0 < n) (hl : l ≤ B) (hB : 2*B ≤ n)
    (ha : a ≤ b) (hb : 4*b ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    av (LargeKT.slice n l) (fun E => flag (¬ Regular n a b u v E)) ≤
      changeError n a b u v B := by
  have hl' : 2*l ≤ n := by omega
  have h₁ := hit_bound hn hl' (range_mono (show 2*a ≤ n by omega))
  have h₂ := hit_bound hn hl' (show back n (2*a) ⊆ range n from sdiff_subset ..)
  have h₃ := cut_bound hn hl' (show 2*(2*b) ≤ n by omega) (Nat.one_le_cast.mpr hu)
  have h₄ := cut_bound hn hl' (show 2*(n/2) ≤ n by omega) (Nat.one_le_cast.mpr hv)
  rw [card_range, Nat.cast_mul, Nat.cast_ofNat] at h₁
  rw [back_card (by omega), Nat.cast_mul, Nat.cast_ofNat] at h₂
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₃
  have h := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
  rw [← av_add, ← av_add, ← av_add] at h
  refine le_trans (av_mono ?_) (h.trans ?_)
  · intro Y _
    unfold Regular flag
    split_ifs <;> first | norm_num1; done | tauto
  · have hlast : (l:ℝ) / n * (↑(n/2 : ℕ) : ℝ) ≤ B := by
      calc
        _ ≤ (l:ℝ) / n * n := by gcongr; omega
        _ = l := div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
        _ ≤ B := by exact_mod_cast hl
    unfold changeError
    apply add_le_add _ (by gcongr)
    apply add_le_add
    · rw [show 4*(B:ℝ)/n*a = ↑B/n*(2*↑a)+↑B/n*(2*↑a) by ring]
      gcongr
    · rw [show 16*((B:ℝ)/n*b)/u^2 = 8*(↑B/n*(2*↑b))/u^2 by ring]
      gcongr

end
end FixT
