module

public import FixT.Move
public import FixT.Deviation

/-! Two scales of exchanges leaving the endpoints unchanged. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT
noncomputable section
variable {n k t a b u v : ℕ} {G : Family} {Y Z X D : Edge}

structure Raised (n a u : ℕ) (Y Z : Edge) : Prop where
  agree : Agrees n a Y Z
  mono : ∀ r, count Y r ≤ count Z r
  gain : ∀ r, 2*a ≤ min r (n-r) → count Y r + u ≤ count Z r

theorem raise_mass (hk : 2 ≤ k) (hn : 2*k ≤ n) (ht : n ≤ 2*t*k)
    (ha : 0 < a) (had : 4*a ≤ n) (u : ℕ) (hg : G ⊆ LargeKT.slice n k) :
    ∃ A ⊆ LargeKT.slice n k,
      mass (LargeKT.slice n k) G ≤ mass (LargeKT.slice n k) A + 16 * (t : ℝ) * u / Real.sqrt a ∧
      ∀ Z ∈ A, ∃ Y ∈ G, Raised n a u Y Z := by
  let L := Ico a (2*a)
  let R := Ico (n-2*a) (n-a)
  have hL : L ⊆ range n := fun _ h => mem_range.mpr (by have := mem_Ico.mp h; omega)
  have hR : R ⊆ range n := fun _ h => mem_range.mpr (by have := mem_Ico.mp h; omega)
  have hl : #L = a := by rw [show #L = _ from Nat.card_Ico ..]; omega
  have hr : #R = a := by rw [show #R = _ from Nat.card_Ico ..]; omega
  have hlt : ∀ i ∈ L, ∀ j ∈ R, i < j := by
    intro i hi j hj
    have := mem_Ico.mp hi
    have := mem_Ico.mp hj
    omega
  obtain ⟨A,hs,hc,h⟩ := move_mass hk hn ht ha hL hR hl hr hlt u G hg
  refine ⟨A,hs,hc,?_⟩
  intro Z hz
  obtain ⟨Y,hy,hm,hd,he⟩ := h Z hz
  refine ⟨Y,hy,⟨fun i hi => he i ?_, fun r => Nat.cast_le.mpr (hm r), ?_⟩⟩
  · simp only [L,R,mem_union,mem_Ico]
    omega
  · intro r hmin
    have h₁ : L ⊆ range r :=
      fun _ hi => mem_range.mpr (by have := mem_Ico.mp hi; omega)
    have h₂ : Disjoint R (range r) := by
      refine disjoint_left.mpr fun i hi hj => ?_
      have := mem_Ico.mp hi
      have := mem_range.mp hj
      omega
    unfold count
    rw [hd r h₁ h₂, Nat.cast_add]

def ramp (n a r : ℕ) : ℝ :=
  if r < 2*a then 0 else if n < r + 2*a then 1 else min ((r:ℝ)/n) 1

theorem ramp_weights (ha : 0 < a) (hn : 4*a ≤ n) : Weights n a (ramp n a) := by
  constructor
  · intro r; unfold ramp; split_ifs <;> positivity
  · intro r; unfold ramp; split_ifs <;> norm_num
  · intro r hr; rw [ramp, ite_eq_left (by omega)]
  · intro r hr; rw [ramp, ite_eq_right (by omega), ite_eq_left (by omega)]

theorem Regular.protected (h : Regular n a b u v D) {i : ℕ} (hi : i ∈ D)
    (hn : D ⊆ range n) : 2*a ≤ i ∧ i < n-2*a := by
  have h₁ := disjoint_left.mp h.1 hi
  have h₂ := disjoint_left.mp h.2.1 hi
  simp only [back,mem_sdiff,mem_range] at h₁ h₂
  have := mem_range.mp (hn hi)
  omega

theorem Regular.agree (h : Regular n a b u v (X \ Z)) (hx : X ⊆ range n)
    (hz : Z ⊆ X) : Agrees n a Z X := by
  intro i hi
  refine ⟨fun hh => ?_, fun hh => hz hh⟩
  by_contra hnot
  have := h.protected (mem_sdiff.mpr ⟨hh,hnot⟩) ((sdiff_subset ..).trans hx)
  omega

theorem Regular.error (h : Regular n a b u v D) (hd : D ⊆ range n)
    (hn : 0 < n) {r : ℕ} (hr : r ≤ n) :
    |count D r - ramp n a r * #D| ≤
      if min r (n-r) < 2*a then 0 else if min r (n-r) ≤ 2*b then (u:ℝ) else v := by
  unfold ramp
  split
  · rename_i hr'
    have he : D ∩ range r = ∅ := disjoint_iff_inter_eq_empty.mp
      (h.1.mono_right (range_mono hr'.le))
    rw [count, he, ite_eq_left (by omega : min r (n-r) < 2*a)]
    simp
  split
  · have he : D ⊆ range r := fun i hi => mem_range.mpr ((h.protected hi hd).2.trans_le (by omega))
    rw [count, inter_eq_left.mpr he]
    split_ifs <;> simp
  rw [min_eq_left ((div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hr)),
    ite_eq_right (by omega : ¬ min r (n-r) < 2*a)]
  have heq : count D r - (r:ℝ) / n * #D = fluct n (range r) D := by
    rw [count, fluct, card_range]
    ring
  rw [heq]
  split
  · exact le_of_not_gt fun hg => h.2.2.1 ⟨r,hr,‹_›,hg⟩
  · exact le_of_not_gt fun hg => h.2.2.2 ⟨r,hr,by omega,hg⟩

def centered (w : ℕ → ℝ) (E : Edge) (r : ℕ) := count E r - w r * #E

theorem centered_sub {w : ℕ → ℝ} (hz : Z ⊆ X) (r : ℕ) :
    centered w (X \ Z) r = centered w X r - centered w Z r := by
  have he : (X \ Z) ∩ range r = (X ∩ range r) \ (Z ∩ range r) := by
    ext; simp only [mem_inter, mem_sdiff]; tauto
  unfold centered count
  rw [he, card_sdiff_of_subset (inter_subset_inter_right hz),
    Nat.cast_sub (card_le_card (inter_subset_inter_right hz)),
    card_sdiff_of_subset hz, Nat.cast_sub (card_le_card hz)]
  ring

/-- Prefix gains cover the errors from either adding or deleting a uniform block. -/
theorem compensate {W : Edge} (hn : 0 < n) (hab : a ≤ b)
    (h₁ : Raised n a u Y W) (h₂ : Raised n b v W Z)
    (hz : Z ∈ LargeKT.slice n k) (hx : X ⊆ range n)
    (hd : D ⊆ range n) (h : Regular n a b u v D)
    (hrel : (X ⊆ Z ∧ D = Z \ X) ∨ (Z ⊆ X ∧ D = X \ Z)) :
    Agrees n a Y X ∧ Dominates n k (ramp n a) Y X := by
  constructor
  · intro i hi
    have hxz : i ∈ X ↔ i ∈ Z := by
      rcases hrel with ⟨hs,rfl⟩ | ⟨hs,rfl⟩
      · exact (h.agree (mem_slice.mp hz).1 hs i hi).symm
      · exact h.agree hx hs i hi
    exact hxz.trans ((h₂.agree i (by omega)).trans (h₁.agree i hi))
  intro r hr
  have he := h.error hd hn hr
  change |centered (ramp n a) D r| ≤ _ at he
  have heq : |centered (ramp n a) D r| =
      |centered (ramp n a) Z r - centered (ramp n a) X r| := by
    rcases hrel with ⟨hs,rfl⟩ | ⟨hs,rfl⟩
    · rw [centered_sub hs]
    · rw [centered_sub hs, abs_sub_comm]
  rw [heq] at he
  have he' := (le_abs_self _).trans he
  unfold centered at he'
  rw [(mem_slice.mp hz).2] at he'
  split_ifs at he'
  · linarith only [he',h₁.mono r,h₂.mono r]
  · linarith only [he',h₁.gain r (by omega),h₂.mono r]
  · linarith only [he',h₁.mono r,h₂.gain r (by omega)]

end
end FixT
