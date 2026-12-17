module

public import LargeKT.Clique
public import Common.Variance

/-! The small clique defect argument. A member of the outer link forces a
missing block in every partition of its complement. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {F : Family} {N n k t : ℕ}

def defect (F : Family) (N k : ℕ) : ℝ :=
  (#(slice N k \ F) : ℝ) / N.choose k

def linkDensity (F : Family) (N k : ℕ) : ℝ :=
  (#(lastLink F N k) : ℝ) / N.choose (k - 1)

private theorem defect_mass (F : Family) (N k : ℕ) :
    mass (slice N k) (slice N k \ F) = defect F N k := by
  rw [mass, inter_eq_right.mpr (sdiff_subset ..), card_slice, defect]

private theorem link_mass (F : Family) (N k : ℕ) :
    mass (slice N (k - 1)) (lastLink F N k) = linkDensity F N k := by
  rw [mass, inter_eq_right.mpr (show lastLink F N k ⊆ slice N (k - 1) from filter_subset ..), card_slice, linkDensity]

theorem defect_nonneg (F : Family) (N k : ℕ) : 0 ≤ defect F N k :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem complement_blocks (hk : 2 ≤ k) (ht : 2 ≤ t) (hN : N = k * t - 1)
    (hfree : ¬ HasMatching F t) {E : Edge} (he : E ∈ lastLink F N k) :
    1 ≤ ((t - 1 : ℕ) : ℝ) * mass ((range N \ E).powersetCard k) (slice N k \ F) := by
  let U := range N \ E
  obtain ⟨he', hmem⟩ := mem_filter.mp he
  have hu : #U = k * (t - 1) := by
    unfold U
    rw [complement_size he', card_range, Nat.mul_sub, Nat.mul_one]
    omega
  have havoid : ¬ HasMatching (U.powersetCard k ∩ F) (t - 1) := by
    rintro ⟨A, ha, hd⟩
    apply hfree
    refine adjoin_matching (ι := Fin (t - 1)) (by rw [Fintype.card_fin]; omega) hmem A
      (fun i => (mem_inter.mp (ha i)).2) hd ?_
    intro i
    have hA : A i ⊆ U := (mem_powersetCard.mp (mem_inter.mp (ha i)).1).1
    apply disjoint_insert_left.mpr
    exact ⟨fun h => Nat.lt_irrefl N (mem_range.mp (mem_sdiff.mp (hA h)).1),
      disjoint_right.mpr (fun _ h => (mem_sdiff.mp (hA h)).2)⟩
  have hsub : U.powersetCard k ⊆ slice N k := powersetCard_mono (sdiff_subset ..)
  have heq : U.powersetCard k ∩ (slice N k \ F) = U.powersetCard k \ F := by
    rw [← inter_sdiff_assoc, inter_eq_left.mpr hsub]
  have hb := missing_density (k := k) (Q := U) (by rw [hu]) havoid
  rw [sdiff_inter_self_left] at hb
  have hp : (0 : ℝ) < #(U.powersetCard k) := by
    rw [card_powersetCard]
    apply Nat.cast_pos.mpr
    exact Nat.choose_pos (by rw [hu]; exact Nat.le_mul_of_pos_right _ (by omega))
  change 1 ≤ ((t - 1 : ℕ) : ℝ) * mass (U.powersetCard k) (slice N k \ F)
  rw [mass, heq, ← mul_div_assoc, le_div_iff₀ hp, one_mul, card_powersetCard]
  exact_mod_cast hb

/-- Variance bound with the actual conditional lower bound on every complete root. -/
theorem clique_link_variance (hk : 2 ≤ k) (ht : 2 ≤ t) (hN : N = k * t - 1)
    (hfree : ¬ HasMatching F t) (hsmall : ((t - 1 : ℕ) : ℝ) * defect F N k ≤ 1) :
    linkDensity F N k * (1 - ((t - 1 : ℕ) : ℝ) * defect F N k)^2 ≤
      defect F N k * (1 - defect F N k) := by
  let D := slice N k \ F
  let d : ℝ := (t - 1 : ℕ)
  let β := defect F N k
  let val := fun E => d * (mass ((range N \ E).powersetCard k) D - β)
  have hp := Nat.mul_le_mul_left k ht
  rw [Nat.mul_two] at hp
  have hv := disjoint_variance (Q := range N) (d := t - 1)
    (show 1 ≤ k - 1 by omega) (show 1 ≤ k by omega)
    (by rw [card_range]; omega)
    (by rw [card_range, Nat.sub_mul, Nat.one_mul, Nat.mul_comm t k]; omega)
    (by rw [card_range, Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one,
          Nat.mul_comm t k]; omega) D
  change av (slice N (k - 1)) (fun E => (d * (mass ((range N \ E).powersetCard k) D -
    mass (slice N k) (slice N k \ F)))^2) ≤ mass (slice N k) (slice N k \ F) *
      (1 - mass (slice N k) (slice N k \ F)) at hv
  rw [defect_mass] at hv
  apply le_trans _ hv
  rw [← link_mass, ← av_indicator, mul_comm, ← av_smul]
  apply av_mono
  intro E _
  change (1 - d * β)^2 * (if E ∈ lastLink F N k then 1 else 0) ≤ (val E)^2
  by_cases he : E ∈ lastLink F N k
  · rw [ite_eq_left he, mul_one]
    have he' : 1 ≤ d * mass ((range N \ E).powersetCard k) D :=
      complement_blocks hk ht hN hfree he
    apply pow_le_pow_left₀ (sub_nonneg.mpr hsmall)
    unfold val
    rw [mul_sub]
    exact sub_le_sub he' le_rfl
  · rw [ite_eq_right he, mul_zero]
    exact sq_nonneg _

theorem clique_root_density (hf : F ⊆ slice n k) (hs : Shifted F)
    (hk : 1 ≤ k) (hN : k ≤ N) (hn : N ≤ n) (hex : N.choose k < #F) :
    defect F N k * N.choose k <
      linkDensity F N k * ((n.choose k : ℝ) - N.choose k) := by
  have hk' : k - 1 ≤ N := by omega
  have h := clique_deficit_budget hf hs hk hk' hn hex
  have hpos : (0 : ℝ) < N.choose k := Nat.cast_pos.mpr (Nat.choose_pos hN)
  have hpos' : (0 : ℝ) < N.choose (k - 1) := Nat.cast_pos.mpr (Nat.choose_pos hk')
  rw [defect, linkDensity, div_mul_cancel₀ _ hpos.ne', div_mul_eq_mul_div,
    lt_div_iff₀ hpos', ← Nat.cast_sub (Nat.choose_le_choose k hn)]
  exact_mod_cast h

/-- Finite small-defect criterion. No asymptotic or probabilistic hypotheses. -/
theorem small_clique (hk : 2 ≤ k) (ht : 2 ≤ t) (hn : k * t ≤ n) (hN : N = k * t - 1)
    (hf : F ⊆ slice n k) (hs : Shifted F) (hfree : ¬ HasMatching F t)
    (hsmall : ((t - 1 : ℕ) : ℝ) * defect F N k ≤ 1 / 5)
    (hratio : 25 * n.choose k ≤ 41 * N.choose k) : #F ≤ N.choose k := by
  have hnk := rank_bounds hk ht
  have hN' : k ≤ N := by omega
  by_contra! hex
  have hroot := clique_root_density hf hs (by omega) hN' (by omega) hex
  have hv := clique_link_variance hk ht hN hfree (by linarith)
  have hratio' : 25 * (n.choose k : ℝ) ≤ 41 * (N.choose k : ℝ) := by exact_mod_cast hratio
  have hp : 0 ≤ linkDensity F N k :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hl : (16 / 25 : ℝ) ≤ (1 - ((t - 1 : ℕ) : ℝ) * defect F N k)^2 := by
    have hle : (4 / 5 : ℝ) ≤ 1 - ((t - 1 : ℕ) : ℝ) * defect F N k := by linarith
    nlinarith
  have hl' : linkDensity F N k * (16 / 25) ≤ defect F N k := by
    apply (mul_le_mul_of_nonneg_left hl hp).trans
    exact hv.trans (by nlinarith [sq_nonneg (defect F N k)])
  have hratio'' : (n.choose k : ℝ) - N.choose k ≤ 16 / 25 * N.choose k := by linarith
  apply hroot.not_ge
  exact (mul_le_mul_of_nonneg_left hratio'' hp).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _))

end

end LargeKT
