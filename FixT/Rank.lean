module

public import FixT.Raise

/-! Average the prefix comparison over the binomial rank. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

variable {n k t r a b u v B : ℕ} {G : Family} {P : Edge → Prop}

theorem nested_ranks (hk : k ≤ n) (hr : r ≤ n) (hkr : k ≤ r+B) (hrk : r ≤ k+B) :
    ∃ A : Finset (Fin n), #A ≤ B ∧ ∀ σ : Perm n,
      (sample σ r ⊆ sample σ k ∧ takeSet σ A = sample σ k \ sample σ r) ∨
      (sample σ k ⊆ sample σ r ∧ takeSet σ A = sample σ r \ sample σ k) := by
  rcases le_total r k with h | h
  · have hi : init n r ⊆ init n k := fun _ hx =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans_le h⟩
    exact ⟨init n k \ init n r, by rw [card_sdiff_of_subset hi, init_card hk, init_card hr]; omega,
      fun σ => .inl ⟨takeSet_mono σ h, takeSet_sdiff ..⟩⟩
  · have hi : init n k ⊆ init n r := fun _ hx =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans_le h⟩
    exact ⟨init n r \ init n k, by rw [card_sdiff_of_subset hi, init_card hr, init_card hk]; omega,
      fun σ => .inr ⟨takeSet_mono σ h, takeSet_sdiff ..⟩⟩

def Transport (n a b u v : ℕ) (G : Family) (P : Edge → Prop) :=
  ∀ Z ∈ G, ∀ X ⊆ range n, ∀ D ⊆ range n, Regular n a b u v D →
    ((X ⊆ Z ∧ D = Z \ X) ∨ (Z ⊆ X ∧ D = X \ Z)) → P X

theorem rank_estimate (hn : 0 < n) (hk : k ≤ n) (hr : r ≤ n)
    (hkr : k ≤ r+B) (hrk : r ≤ k+B) (hB : 2*B ≤ n)
    (ha : a ≤ b) (hb : 4*b ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : Transport n a b u v G P) :
    mass (LargeKT.slice n k) G ≤ av (LargeKT.slice n r) (fun X => flag (P X)) +
      changeError n a b u v B := by
  obtain ⟨A,hA,hrel⟩ := nested_ranks hk hr hkr hrk
  have he := regular_bound hn hA hB ha hb hu hv
  rw [← perm_mean A rfl] at he
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← av_indicator, ← perm_mean _ (init_card hk), ← perm_mean _ (init_card hr),
    ← meanPerm_add]
  apply meanPerm_le
  intro σ
  have hp := flag_nonneg (P (sample σ r))
  have hq := flag_nonneg (¬ Regular n a b u v (takeSet σ A))
  change (if sample σ k ∈ G then (1 : ℝ) else 0) ≤ flag (P (sample σ r)) + _
  split
  · rename_i hg
    by_cases hreg : Regular n a b u v (takeSet σ A)
    · exact le_add_of_le_of_nonneg (flag_of _ (h _ hg _ (takeSet_subset ..) _
        (takeSet_subset ..) hreg (hrel σ))).ge hq
    · exact le_add_of_nonneg_of_le hp (flag_of _ hreg).ge
  · exact add_nonneg hp hq

theorem rank_average (ht : 3 ≤ t) (hn : 0 < n) (hk : k ≤ n) (hB : 2*B ≤ n)
    (ha : a ≤ b) (hb : 4*b ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hBp : 0 < B) (hc : |(n:ℝ)*p t-k| ≤ (B:ℝ)/2)
    (h : Transport n a b u v G P) :
    mass (LargeKT.slice n k) G ≤ prob t (range n) P +
      changeError n a b u v B + 4*(n:ℝ)/B^2 := by
  let g (r : ℕ) := 4/(B:ℝ)^2 * ((r:ℝ) - # (range n) * p t)^2
  let f (E : Edge) := flag (P E)
  let C := changeError n a b u v B
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hp' : 0 ≤ 1-p t := by linarith
  have hB' : (0:ℝ) < B := by exact_mod_cast hBp
  have hvar : bern (p t) (range n) (fun E => g #E) ≤ 4*(n:ℝ)/B^2 := by
    unfold g
    have hh := bern_variance (p t) (range n)
    unfold centeredCount at hh
    rw [bern_mul, hh, card_range]
    have hle : n * p t * (1-p t) ≤ (n:ℝ) :=
      (mul_le_of_le_one_right (by positivity) (by linarith)).trans
        (mul_le_of_le_one_right (by positivity) (by linarith))
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4/(B:ℝ)^2)).trans_eq (by ring)
  have hineq (r : ℕ) (hr : r ≤ n) :
      mass (LargeKT.slice n k) G ≤ av (LargeKT.slice n r) f + C + g r := by
    by_cases hd : |(r:ℝ) - n*p t| ≤ (B:ℝ)/2
    · have h₁ : k ≤ r+B := by
        exact_mod_cast (show (k:ℝ) ≤ r + (B:ℝ) by linarith [abs_le.mp hd,abs_le.mp hc])
      have h₂ : r ≤ k+B := by
        exact_mod_cast (show (r:ℝ) ≤ k + (B:ℝ) by linarith [abs_le.mp hd,abs_le.mp hc])
      exact (rank_estimate hn hk hr h₁ h₂ hB ha hb hu hv h).trans
        (le_add_of_nonneg_right (by unfold g; positivity))
    · have hg : 1 ≤ g r := by
        have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (B:ℝ)/2) (le_of_not_ge hd) 2
        rw [sq_abs] at hs
        unfold g
        rw [card_range, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have hf : 0 ≤ av (LargeKT.slice n r) f :=
        div_nonneg (sum_nonneg (fun _ _ => flag_nonneg _)) (Nat.cast_nonneg _)
      exact (mass_le_one ..).trans (le_add_of_nonneg_of_le
        (add_nonneg hf (by unfold C changeError; positivity)) hg)
  have hsum : bern (p t) (range n) (fun _ => mass (LargeKT.slice n k) G) ≤
      bern (p t) (range n) f + bern (p t) (range n) (fun _ => C) +
      bern (p t) (range n) (fun E => g #E) := by
    rw [bern_card _ _ (fun _ => mass (LargeKT.slice n k) G), bern_by_rank,
      bern_card _ _ (fun _ => C), bern_card, ← sum_add_distrib, ← sum_add_distrib, card_range]
    apply sum_le_sum
    intro r hr
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hineq r (Nat.le_of_lt_succ (mem_range.mp hr)))
      (by unfold binWeight; positivity)
  rw [bern_const, bern_const] at hsum
  exact hsum.trans (add_le_add le_rfl hvar)

end
end FixT
