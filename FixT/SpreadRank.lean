module

public import FixT.SpreadThreshold

/-! Stochastic domination conditioned on a nonempty head. The averaging
operator on nested uniform slices provides the rank comparison. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge
namespace FixT.Spread
noncomputable section

variable {z g : ℝ} {s i j : ℕ} {H V : Edge}

private theorem weight_order (hz : 0 ≤ z) (hzg : z ≤ g) (hg : g ≤ 1)
    (h : i ≤ j) (hj : j ≤ s) :
    binWeight s g i * binWeight s z j ≤ binWeight s z i * binWeight s g j := by
  have h₀ := hz.trans hzg
  have h₁ := sub_nonneg.mpr hg
  have h₂ := sub_nonneg.mpr (hzg.trans hg)
  have hh := pow_le_pow_left₀ (mul_nonneg h₁ hz)
    (show (1-g)*z ≤ (1-z)*g by linarith) (j-i)
  rw [mul_pow,mul_pow] at hh
  have he : s-i = s-j+(j-i) := by omega
  have ht : ∀ x : ℝ, x^j = x^i*x^(j-i) := fun x => by rw [← pow_add,Nat.add_sub_of_le h]
  unfold binWeight
  rw [ht z,ht g,he,pow_add,pow_add]
  linarith only [mul_le_mul_of_nonneg_left hh (show
    0 ≤ (s.choose i:ℝ)*s.choose j*g^i*z^i*(1-g)^(s-j)*(1-z)^(s-j) by positivity)]

private theorem decreasing_rank (f : Edge → ℝ) (hf : ∀ X ⊆ H, ∀ Y ⊆ H, X ⊆ Y → f Y ≤ f X)
    (h : i ≤ j) (hj : j ≤ #H) :
    av (H.powersetCard j) f ≤ av (H.powersetCard i) f := by
  rw [← av_nested_slice h hj]
  apply av_mono
  intro A ha
  have hi : i ≤ #A := h.trans_eq (mem_powersetCard.mp ha).2.symm
  have hs := (mem_powersetCard.mp ha).1
  refine le_trans (av_const (slice_nonempty hi) _).ge (av_mono ?_)
  intro D hd
  have hh := (mem_powersetCard.mp hd).1
  exact hf D (hh.trans hs) A hs hh

private theorem erase_zero_sum (z : ℝ) (H : Edge) (f : Edge → ℝ) :
    bern z H (fun D => if D = ∅ then 0 else f D) =
      ∑ i ∈ (range (#H+1)).erase 0, binWeight #H z i * av (H.powersetCard i) f := by
  rw [bern_by_rank,← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos #H))]
  have hzero : av (H.powersetCard 0) (fun D => if D = ∅ then 0 else f D) = 0 := by
    rw [av, sum_eq_zero,zero_div]
    intro D hd
    rw [card_eq_zero.mp (mem_powersetCard.mp hd).2,ite_eq_left rfl]
  rw [hzero,mul_zero,zero_add]
  apply sum_congr rfl
  intro i hi
  congr 1
  apply av_congr
  intro D hd
  apply ite_eq_right
  intro h
  exact (mem_erase.mp hi).1 ((mem_powersetCard.mp hd).2.symm.trans (card_eq_zero.mpr h))

private theorem mass_positive_ranks (z : ℝ) (H : Edge) :
    ∑ i ∈ (range (#H+1)).erase 0, binWeight #H z i = 1-(1-z)^#H := by
  have hh := split_empty z H (fun _ => 1)
  rw [bern_one,mul_one,erase_zero_sum] at hh
  have he (i : ℕ) (hi : i ∈ (range (#H+1)).erase 0) :
      binWeight #H z i * av (H.powersetCard i) (fun _ => 1) = binWeight #H z i := by
    rw [av_const (slice_nonempty (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2))),mul_one]
  rw [sum_congr rfl he] at hh
  linarith

theorem nonempty_rank (hz : 0 ≤ z) (hzg : z ≤ g) (hg : g ≤ 1)
    (f : Edge → ℝ) (hf : ∀ X ⊆ H, ∀ Y ⊆ H, X ⊆ Y → f Y ≤ f X) :
    (1-(1-z)^#H)*bern g H (fun D => if D = ∅ then 0 else f D) ≤
      (1-(1-g)^#H)*bern z H (fun D => if D = ∅ then 0 else f D) := by
  let S := (range (#H+1)).erase 0
  let p := binWeight #H g
  let q := binWeight #H z
  let u := fun i => av (H.powersetCard i) f
  have pair (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      q i*(p j*u j) + q j*(p i*u i) ≤ p i*(q j*u j)+p j*(q i*u i) := by
    have h₁ := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)
    have h₂ := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)
    unfold p q u
    rcases le_total i j with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr (weight_order hz hzg hg h h₂))
        (sub_nonneg.mpr (decreasing_rank f hf h h₂))]
    linarith only [mul_nonneg (sub_nonneg.mpr (weight_order hz hzg hg h h₁))
      (sub_nonneg.mpr (decreasing_rank f hf h h₁))]
  have hsum := sum_le_sum (s := S) fun i hi => sum_le_sum (s := S) fun j hj => pair i hi j hj
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hsum
  rw [erase_zero_sum,erase_zero_sum,← mass_positive_ranks,← mass_positive_ranks]
  unfold S p q u at hsum
  linarith only [hsum]

end
end FixT.Spread
