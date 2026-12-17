module

public import Common.Star
public import Common.Variance

/-!
# Lifting slices in the star case

Lift conditional missing blocks of rank `k - 1` to the slice of rank `k`. Nested
averaging on complements and convexity of the square give a second moment bound
for the equal-rank kernel. Then combine blocking with the strict star budget.
-/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q V H : Edge} {A F : Family} {r s k n t : ℕ}

/-- Taking complements preserves uniform slice averages. -/
theorem av_complement_slice (h : r + s = #Q) (f : Edge → ℝ) :
    av (Q.powersetCard r) (fun E => f (Q \ E)) = av (Q.powersetCard s) f := by
  unfold av
  rw [card_powersetCard, card_powersetCard, Nat.choose_symm_of_eq_add h.symm]
  congr 1
  refine sum_bij' (fun E _ => Q \ E) (fun E _ => Q \ E) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun E he => mem_powersetCard.mpr ⟨sdiff_subset .., by rw [complement_size he]; omega⟩
  · exact fun E he => mem_powersetCard.mpr ⟨sdiff_subset .., by rw [complement_size he]; omega⟩
  · intro E he
    rw [sdiff_sdiff_self_left, inter_eq_right.mpr (mem_powersetCard.mp he).1]
  · intro E he
    rw [sdiff_sdiff_self_left, inter_eq_right.mpr (mem_powersetCard.mp he).1]

theorem av_nested_slice (h : s ≤ r) (hr : r ≤ #Q) (f : Edge → ℝ) :
    av (Q.powersetCard r) (fun E => av (E.powersetCard s) f) = av (Q.powersetCard s) f := by
  rw [← av_complement_slice (show #Q - r + r = #Q by omega)]
  have hh := kernel_mean (Q := Q) (r := #Q - r) (s := s) (by omega) 1 f
  unfold kernel at hh
  simpa only [one_mul] using hh

theorem av_sq_le_sqMean (hA : A.Nonempty) (f : Edge → ℝ) :
    (av A f) ^ 2 ≤ sqMean A f := by
  have hh : av A (fun E => 2 * av A f * f E) ≤ av A (fun E => f E ^ 2 + (av A f) ^ 2) :=
    av_mono fun E _ => by nlinarith [sq_nonneg (f E - av A f)]
  rw [av_smul, av_add, av_const hA] at hh
  unfold sqMean
  linarith

/-- Increasing the rank of the avoided block can only increase the second moment of the
conditional mean. -/
theorem kernel_sqMean_lift (hr : r ≤ k) (hks : k + s ≤ #Q) (d : ℝ) (f : Edge → ℝ) :
    sqMean (Q.powersetCard r) (kernel Q s d f) ≤ sqMean (Q.powersetCard k) (kernel Q s d f) := by
  let g := fun W : Edge => d * av (W.powersetCard s) f
  have hcomp (a : ℕ) (ha : a ≤ #Q) :
      sqMean (Q.powersetCard a) (kernel Q s d f) =
        av (Q.powersetCard (#Q - a)) (fun W => g W ^ 2) :=
    av_complement_slice (show a + (#Q - a) = #Q by omega) (fun W => g W ^ 2)
  rw [hcomp r (by omega), hcomp k (by omega),
    ← av_nested_slice (show #Q - k ≤ #Q - r by omega) (Nat.sub_le _ _)]
  refine av_mono ?_
  intro W hW
  have hw := (mem_powersetCard.mp hW).2
  have hsub : #Q - k ≤ #W := by omega
  have hav : av (W.powersetCard (#Q - k)) g = g W := by
    unfold g
    rw [av_smul, av_nested_slice (by omega) hsub]
  rw [← hav]
  exact av_sq_le_sqMean (slice_nonempty hsub) g


/-- Once an actual tail edge is fixed, every uniform choice of disjoint link blocks
encounters at least one missing link. -/
theorem missing_links_given_tail {E : Edge} (ht : 1 ≤ t) (hn : k * t ≤ n)
    (hfree : ¬ HasMatching F t) (hh : #H = t - 1) (hH : H ⊆ range n)
    (he : E ∈ (range n \ H).powersetCard k) (hF : E ∈ F) :
    1 ≤ ∑ i : H, mass (((range n \ H) \ E).powersetCard (k - 1))
      (missingLink (range n \ H) k F i) := by
  let V := range n \ H
  let W := V \ E
  let A := W.powersetCard (k - 1)
  let D := fun i : H => missingLink V k F i
  have hev := (mem_powersetCard.mp he).1
  have hsize : (k - 1) * Fintype.card H ≤ #W := by
    unfold W V
    rw [complement_size he, tail_ground_card hH, Fintype.card_coe, hh, Nat.sub_mul,
      Nat.one_mul, Nat.mul_sub, Nat.mul_one]
    omega
  have hb : (#W).choose (k - 1) ≤ ∑ i, #(A ∩ D i) := by
    apply blocking_families hsize (fun i => A ∩ D i)
    intro P hp hd
    by_contra! h
    have hpw := fun i => (mem_powersetCard.mp (hp i)).1
    apply hfree
    refine adjoin_matching (ι := H) (by rw [Fintype.card_coe, hh, Nat.sub_add_cancel ht]) hF
      (fun i => insert i.val (P i)) ?_ (linked_disjoint (sdiff_subset ..) hpw hd) ?_
    · intro i
      by_contra hni
      exact h i (mem_inter.mpr ⟨hp i, mem_filter.mpr ⟨powersetCard_mono (sdiff_subset ..) (hp i), hni⟩⟩)
    · intro i
      refine disjoint_insert_right.mpr ⟨fun hi => (mem_sdiff.mp (hev hi)).2 i.property, ?_⟩
      exact disjoint_right.mpr fun _ hx => (mem_sdiff.mp (hpw i hx)).2
  have hkW : k - 1 ≤ #W := by
    unfold W V
    rw [complement_size he, tail_ground_card hH, hh]
    by_cases h : t = 1
    · subst t
      simp at hh
      subst H
      exfalso
      apply hfree
      exact ⟨fun _ => E, fun _ => hF, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    have h2 : k * 2 ≤ n := (Nat.mul_le_mul_left k (show 2 ≤ t by omega)).trans hn
    have h3 := Nat.mul_le_mul_left (k - 1) (show 1 ≤ t - 1 by omega)
    rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one] at h3
    omega
  have hden : (0 : ℝ) < #A := Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty hkW))
  change 1 ≤ ∑ i, (#(A ∩ D i) : ℝ) / #A
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  rw [← div_eq_mul_inv, le_div_iff₀ hden, one_mul]
  exact_mod_cast (show #A ≤ ∑ i, #(A ∩ D i) by rwa [show #A = (#W).choose (k - 1) from
    card_powersetCard _ _])

theorem star_link_budget {t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : k * t ≤ n)
    (hu : n ≤ k * t + t - 2) (hf : F ⊆ slice n k) (hH : H ⊆ range n) (hh : #H = t - 1)
    (hex : star n k t < #F) :
    (∑ i : H, mass ((range n \ H).powersetCard (k - 1))
      (missingLink (range n \ H) k F i)) < (t : ℝ) * mass ((range n \ H).powersetCard k) F := by
  let V := range n \ H
  have hm : #V = n - (t - 1) := by rw [show #V = n - #H from tail_ground_card hH, hh]
  have hmlo : k ≤ #V := by
    have h := Nat.mul_le_mul_right t hk
    have h' := Nat.mul_le_mul_right (t - 1) hk
    rw [Nat.one_mul, Nat.mul_sub, Nat.mul_one] at h'
    omega
  have hmhi : #V ≤ k * t := by omega
  have hratio : #((V).powersetCard k) ≤ t * #(V.powersetCard (k - 1)) := by
    rw [card_powersetCard, card_powersetCard]
    apply Nat.le_of_mul_le_mul_right _ hk
    have h := Nat.choose_succ_right_eq (#V) (k - 1)
    rw [Nat.sub_add_cancel hk] at h
    rw [h, Nat.mul_comm t, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_comm t]; omega)
  have hb : deficit V H k F < #(V.powersetCard k ∩ F) := strict_star_budget hk hf hH hh hex
  let A := V.powersetCard (k - 1)
  let B := V.powersetCard k
  have hpA : (0 : ℝ) < #A := Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty (by omega)))
  have hpB : (0 : ℝ) < #B := Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty hmlo))
  have hs : ∑ i : H, mass A (missingLink V k F i) = (deficit V H k F : ℝ) / #A := by
    unfold mass deficit
    simp only [Nat.cast_sum, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [inter_eq_right.mpr (show missingLink V k F i ⊆ A from filter_subset _ _)]
  change ∑ i : H, mass A (missingLink V k F i) < (t : ℝ) * ((#(B ∩ F) : ℝ) / #B)
  rw [hs, ← mul_div_assoc, div_lt_div_iff₀ hpA hpB]
  have hb' : (deficit V H k F : ℝ) < #(B ∩ F) := by exact_mod_cast hb
  have hr' : (#B : ℝ) ≤ (t : ℝ) * #A := by exact_mod_cast hratio
  exact (mul_lt_mul_of_pos_right hb' hpB).trans_le
    (by simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (#(B ∩ F))))


theorem link_joint_mass {d : ℝ} (hrs : k + r ≤ #Q)
    (hvar : sqMean (Q.powersetCard r) (kernel Q k d (centered (Q.powersetCard k) F)) ≤
      mass (Q.powersetCard k) F / 100) (D : Family) :
    d * av (Q.powersetCard k) (fun E => (if E ∈ F then (1 : ℝ) else 0) *
      mass ((Q \ E).powersetCard r) D) ≤
      (d * mass (Q.powersetCard k) F + 1 / 20) * mass (Q.powersetCard r) D +
        mass (Q.powersetCard k) F / 20 := by
  let A := Q.powersetCard k
  let B := Q.powersetCard r
  let β := mass A F
  let I := fun E => if E ∈ F then (1 : ℝ) else 0
  let J := fun E => if E ∈ D then (1 : ℝ) else 0
  let g := kernel Q k d (centered A F)
  let M := fun E => mass ((Q \ E).powersetCard r) D
  have hl : av B (fun E => J E * g E) ≤ mass B D / 20 + β / 20 := by
    have haux : av B (fun E => J E * g E) ≤
        av B (fun E => (1 / 20) * J E + 5 * g E ^ 2) := by
      refine av_mono ?_
      intro E _
      have hh : J E ^ 2 = J E := by unfold J; split <;> ring
      nlinarith [sq_nonneg (J E - 10 * g E)]
    rw [av_add, av_smul, av_smul, show av B J = mass B D from av_indicator ..] at haux
    change av B (fun E => g E ^ 2) ≤ β / 100 at hvar
    linarith
  have hmean : av A (kernel Q r d J) = d * mass B D := by
    rw [kernel_mean hrs, av_indicator]
  have heq : av B (fun E => J E * g E) =
      d * av A (fun E => I E * M E) - β * (d * mass B D) := by
    change av B (fun E => J E * kernel Q k d (centered A F) E) = _
    rw [kernel_adjoint, ← hmean, ← av_smul, ← av_smul, ← av_sub]
    refine av_congr ?_
    intro E _
    have hM : kernel Q r d J E = d * M E := by rw [kernel, av_indicator]
    change (I E - β) * kernel Q r d J E = _
    rw [hM]
    ring
  rw [heq] at hl
  change d * av A (fun E => I E * M E) ≤ (d * β + 1 / 20) * mass B D + β / 20
  linarith

theorem av_sum_over {ι : Type} [Fintype ι] (A : Family) (f : ι → Edge → ℝ) :
    av A (fun E => ∑ i, f i E) = ∑ i, av A (f i) := by
  unfold av
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

private theorem blocking_mass_sum {d : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t) (hn : k * t ≤ n)
    (hfree : ¬ HasMatching F t) (hH : H ⊆ range n) (hh : #H = t - 1)
    (hrs : k + (k - 1) ≤ #(range n \ H))
    (hvar : sqMean ((range n \ H).powersetCard (k - 1))
      (kernel (range n \ H) k d (centered ((range n \ H).powersetCard k) F)) ≤
      mass ((range n \ H).powersetCard k) F / 100) :
    let A := (range n \ H).powersetCard k
    let B := (range n \ H).powersetCard (k - 1)
    d * mass A F ≤ (d * mass A F + 1 / 20) *
      (∑ i : H, mass B (missingLink (range n \ H) k F i)) + (#H : ℝ) * (mass A F / 20) := by
  intro A B
  let V := range n \ H
  let I := fun E => if E ∈ F then (1 : ℝ) else 0
  let D := fun i : H => missingLink V k F i
  let M := fun i : H => fun E => mass ((V \ E).powersetCard (k - 1)) (D i)
  have hh' : av A I ≤ av A (fun E => ∑ i, I E * M i E) := by
    refine av_mono ?_
    intro E he
    rw [← mul_sum]
    by_cases hF : E ∈ F
    · rw [show I E = 1 from ite_eq_left hF, one_mul]
      exact missing_links_given_tail ht hn hfree hh hH he hF
    · simp [I, hF]
  rw [av_sum_over A (fun i E => I E * M i E), show av A I = mass A F from av_indicator ..] at hh'
  refine le_trans (mul_le_mul_of_nonneg_left hh' hd) ?_
  rw [mul_sum, mul_sum]
  have hconst : (#H : ℝ) * (mass A F / 20) = ∑ _i : H, mass A F / 20 := by simp
  rw [hconst, ← sum_add_distrib]
  exact sum_le_sum (fun i _ => link_joint_mass hrs hvar (D i))


/-- The variance bound for the equal-rank disjoint kernel resolves the small star defect
case. -/
theorem small_star_of_variance {n k t d : ℕ} {H : Edge} {F : Family}
    (hk : 2 ≤ k) (ht : 100 ≤ t) (hn : k * t ≤ n) (hu : n ≤ k * t + t - 2)
    (hd : t ≤ 3 * d) (hf : F ⊆ slice n k) (hfree : ¬ HasMatching F t)
    (hH : H ⊆ range n) (hh : #H = t - 1)
    (hsmall : (t : ℝ) * mass ((range n \ H).powersetCard k) F ≤ 1 / 1000)
    (hvar : sqMean ((range n \ H).powersetCard k)
      (kernel (range n \ H) k (d : ℝ) (centered ((range n \ H).powersetCard k) F)) ≤
      mass ((range n \ H).powersetCard k) F / 100) :
    #F ≤ star n k t := by
  by_contra! hex
  have hkk : k + k ≤ #(range n \ H) := by
    have haux := Nat.mul_le_mul_left (k - 1) (show 3 ≤ t by omega)
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul] at haux
    rw [tail_ground_card hH, hh]
    omega
  let A := (range n \ H).powersetCard k
  let β := mass A F
  let Γ := ∑ i : H, mass ((range n \ H).powersetCard (k - 1))
    (missingLink (range n \ H) k F i)
  have hβ : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hΓ : Γ < (t : ℝ) * β := star_link_budget (by omega) (by omega) hn hu hf hH hh hex
  have hv := (kernel_sqMean_lift (Nat.sub_le k 1) hkk (d : ℝ) (centered A F)).trans hvar
  have hm : (d : ℝ) * β ≤ (d * β + 1 / 20) * Γ + (#H : ℝ) * (β / 20) :=
    blocking_mass_sum (Nat.cast_nonneg d) (by omega) hn hfree hH hh (by omega) hv
  have hdb : (0 : ℝ) ≤ d * β := mul_nonneg (Nat.cast_nonneg _) hβ
  have hstrict : (d : ℝ) * β < (d * β + 1 / 20) * ((t : ℝ) * β) + (#H : ℝ) * (β / 20) :=
    hm.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left hΓ (by linarith)) _)
  change (t : ℝ) * β ≤ 1 / 1000 at hsmall
  have htd : (t : ℝ) ≤ 3 * d := by exact_mod_cast hd
  have hHt : (#H : ℝ) ≤ t := by exact_mod_cast (show #H ≤ t by omega)
  linarith only [hstrict, hdb, mul_le_mul_of_nonneg_left hsmall hdb,
    mul_le_mul_of_nonneg_right htd hβ, mul_le_mul_of_nonneg_right hHt hβ]

end

end LargeKT

