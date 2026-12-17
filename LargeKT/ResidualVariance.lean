module

public import LargeKT.Cancelled

/-! A second factor of contraction on functions orthogonal to the point indicators. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {f : Edge → ℝ} {A Q : Edge} {i j k d : ℕ}

def ZeroGradient (Q : Edge) (k : ℕ) (f : Edge → ℝ) : Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j →
    av ((reduced Q i j).powersetCard (k - 1)) (grad i j f) = 0

private theorem exclusive_point_sum (hi : i ∈ Q) (hij : i ≠ j) (hk : 1 ≤ k)
    (f : Edge → ℝ) :
    (∑ E ∈ (Q.powersetCard k).filter (fun E => i ∈ E ∧ j ∉ E), f E) =
      ∑ A ∈ (reduced Q i j).powersetCard (k - 1), f (insert i A) := by
  symm
  refine sum_bij' (fun A _ => insert i A) (fun E _ => E.erase i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A ha
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp ha
    have hia : i ∉ A := fun h => notMem_erase _ _ (mem_erase.mp (hs h)).2
    have hja : j ∉ A := fun h => notMem_erase _ _ (hs h)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi ?_, ?_⟩,
      mem_insert_self .., by simp [hij.symm, hja]⟩
    · exact fun _ h => (mem_erase.mp (mem_erase.mp (hs h)).2).2
    · rw [card_insert_of_notMem hia, hc, Nat.sub_add_cancel hk]
  · intro E he
    obtain ⟨he, hi', hj'⟩ := mem_filter.mp he
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hi', hc]⟩
    intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hj', mem_erase.mpr ⟨hne, hs hx⟩⟩
  · intro A ha
    exact erase_insert (fun h =>
      notMem_erase _ _ (mem_erase.mp ((mem_powersetCard.mp ha).1 h)).2)
  · exact fun _ he => insert_erase (mem_filter.mp he).2.1

theorem zeroGradient_of_point_sums (hk : 1 ≤ k)
    (h : ∀ i ∈ Q, ∑ E ∈ (Q.powersetCard k).filter (fun E => i ∈ E), f E = 0) :
    ZeroGradient Q k f := by
  intro i hi j hj hij
  have hi' := sum_filter_add_sum_filter_not ((Q.powersetCard k).filter (fun E => i ∈ E))
    (fun E => j ∈ E) f
  have hj' := sum_filter_add_sum_filter_not ((Q.powersetCard k).filter (fun E => j ∈ E))
    (fun E => i ∈ E) f
  have he : reduced Q j i = reduced Q i j := by ext; simp [reduced, and_left_comm]
  rw [h _ hi, filter_filter, filter_filter, exclusive_point_sum hi hij hk] at hi'
  rw [h _ hj, filter_filter, filter_filter, exclusive_point_sum hj hij.symm hk, he] at hj'
  simp only [and_comm] at hi' hj'
  unfold av grad
  rw [sum_sub_distrib, show (∑ A ∈ (reduced Q i j).powersetCard (k - 1), f (insert i A)) -
      (∑ A ∈ (reduced Q i j).powersetCard (k - 1), f (insert j A)) = 0 by linarith, zero_div]

private theorem grad_step (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) (hk : 2 ≤ k)
    (hq : 2*k ≤ #Q) (ha : A ∈ (reduced Q i j).powersetCard (k - 1)) (d : ℕ) (f : Edge → ℝ) :
    grad i j (kernel Q k (d^2) f) A = -((d : ℝ) * hitRatio Q k) *
      kernel (reduced Q i j) (k - 1) d (grad i j f) A := by
  rw [grad_kernel hi hj hij hk hq ha, kernel]
  ring

private theorem gradient_preserved (hk : 2 ≤ k) (hd : 1 ≤ d) (hz : ZeroGradient Q k f)
    (hs : SecondBound Q k f) (hsize : d * k ≤ #Q - k) :
    ZeroGradient Q k (kernel Q k (d^2) f) ∧ SecondBound Q k (kernel Q k (d^2) f) := by
  have h₁ := Nat.le_mul_of_pos_left k hd
  have hq : 2 * k ≤ #Q := by omega
  constructor
  · intro i hi j hj hij
    have h := reduced_size hi hj hij hk hd hsize
    have hr := Nat.le_mul_of_pos_left (k - 1) hd
    have hr' : k - 1 + (k - 1) ≤ #(reduced Q i j) := by omega
    rw [av_congr (fun E he => grad_step hi hj hij hk hq he d f), av_smul,
      kernel_mean hr', hz i hi j hj hij, mul_zero, mul_zero]
  · intro i hi j hj hij A ha u hu v hv hva
    have h := reduced_size hi hj hij hk hd hsize
    have hsw := (hs i hi j hj hij).kernel (by omega) h
    have hr := hsw.reverse ha hu hv hva
    rw [grad_step hi hj hij hk hq ha, grad_step hi hj hij hk hq (swap_inside ha hu hv)]
    obtain ⟨hlo, hhi⟩ := hitRatio_range hk hd hsize
    linarith [mul_le_mul_of_nonneg_left hr hlo]

theorem high_order_bound (hk : 2 ≤ k) (hq : 2*k ≤ #Q)
    (hz : ZeroGradient Q k f) (hs : SecondBound Q k f)
    (h0 : av (Q.powersetCard k) f = 0) : sqMean (Q.powersetCard k) f ≤ (k : ℝ)^2 * k^2 := by
  have hsw : SwapBound Q k (fun A => f A / k) := by
    intro X hx i hi j hj hjx
    obtain ⟨hsx, hc⟩ := mem_powersetCard.mp hx
    have hiq := hsx hi
    have hij := ne_of_mem_of_not_mem hi hjx
    let A := X.erase i
    let R := reduced Q i j
    have ha : A ∈ R.powersetCard (k - 1) := by
      refine mem_powersetCard.mpr ⟨?_, by unfold A; rw [card_erase_of_mem hi, hc]⟩
      intro x he
      obtain ⟨hxi, hx'⟩ := mem_erase.mp he
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hx' hjx, mem_erase.mpr ⟨hxi, hsx hx'⟩⟩
    have he : X.map (Equiv.swap i j).toEmbedding = insert j A := by
      ext x
      simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def, mem_insert, A, mem_erase]
      split_ifs <;> grind
    have hn := slice_nonempty (show k - 1 ≤ #R by
      unfold R; rw [reduced_card hiq hj hij]; omega)
    let g := grad i j f
    have hmean : av (R.powersetCard (k - 1)) g = 0 := hz i hiq j hj hij
    have hbound : g A ≤ (k : ℝ) := by
      have hav : av (R.powersetCard (k - 1)) (fun _ => g A) ≤
          av (R.powersetCard (k - 1)) (fun B => g B + k) := by
        apply av_mono
        intro B hb
        have hl : #(A \ B) ≤ k := (card_le_card (sdiff_subset ..)).trans
          ((mem_powersetCard.mp ha).2.le.trans (Nat.sub_le ..))
        exact ((hs i hiq j hj hij).path ha hb).trans
          (add_le_add le_rfl (Nat.cast_le.mpr hl))
      rwa [av_const hn, av_add, av_const hn, hmean, zero_add] at hav
    have hins : insert i A = X := insert_erase hi
    unfold g grad at hbound
    rw [hins, ← he] at hbound
    dsimp only
    rwa [← sub_le_iff_le_add', ← sub_div, div_le_one (Nat.cast_pos.mpr (by omega : 0 < k))]
  have hm : av (Q.powersetCard k) (fun E => f E / k) = 0 := by
    simp_rw [div_eq_inv_mul, av_smul, h0, mul_zero]
  have hb := hsw.bounded hm (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rw [sqMean, sqMean, ← av_smul]
  have hp : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact le_of_eq (av_congr fun E _ => by field_simp)

/-- Uniform second-order contraction on the subspace with zero mean and zero
mean transposition derivatives. -/
theorem high_order_contraction (hk : 2 ≤ k) (hd : 1 ≤ d) (hsize : d * k ≤ #Q - k)
    (hz : ZeroGradient Q k f) (hs : SecondBound Q k f)
    (h0 : av (Q.powersetCard k) f = 0) :
    sqMean (Q.powersetCard k) (kernel Q k (d^2) f) ≤ sqMean (Q.powersetCard k) f := by
  let S := Q.powersetCard k
  let T := kernel Q k (d^2)
  let E := sqMean S
  have hl := Nat.le_mul_of_pos_left k hd
  have hq : 2*k ≤ #Q := by omega
  by_contra! hbad
  let δ := E (T f) - E f
  have hδ : 0 < δ := sub_pos.mpr hbad
  have hiter : ∀ n : ℕ, ∃ g, ZeroGradient Q k g ∧ SecondBound Q k g ∧ av S g = 0 ∧
      E f + n * δ ≤ E g ∧ E g + δ ≤ E (T g) := by
    intro n
    induction n with
    | zero => exact ⟨f, hz, hs, h0, by simp, by unfold δ; linarith⟩
    | succ n ih =>
      obtain ⟨g, hg, hsg, hm, he, he'⟩ := ih
      have hstep : 2 * E (T g) ≤ E g + E (T (T g)) := kernel_convex_step Q k k (d^2) g
      obtain ⟨hz', hs'⟩ := gradient_preserved hk hd hg hsg hsize
      refine ⟨T g, hz', hs', ?_, ?_, ?_⟩
      · unfold T S
        rw [kernel_mean (by omega : k + k ≤ #Q), hm, mul_zero]
      · rw [Nat.cast_succ]; linarith
      · linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((k : ℝ)^2 * k^2 - E f) / δ)
  obtain ⟨g, hg, hsg, hm, he, _⟩ := hiter n
  have hupper : E g ≤ (k : ℝ)^2 * k^2 := high_order_bound hk hq hg hsg hm
  have hgt := (div_lt_iff₀ hδ).mp hn
  linarith

end

end LargeKT
