module

public import LargeKT.DenseCase

/-! The weak-vertex step of homogeneous completion. -/

@[expose] public section

open Finset

namespace LargeKT

variable {Q : Edge} {s k d v : ℕ} {F D Z : Family}

private theorem select_link_block (hk : 3 ≤ k) (hd : 1 ≤ d) (hsize : d*k ≤ #Q - k)
    (hD : density Q k D ≤ 1 / 10^88)
    (hZ : density Q (k-1) Z ≤ 99/100)
    (hlink : density Q (k-1) F + density Q (k-1) Z = 1) :
    ∃ E ∈ Q.powersetCard (k-1) ∩ F,
      (d : ℝ) * (density (Q \ E) k D - density Q k D) ≤ 1/10^33 ∧
      (d : ℝ) * (density (Q \ E) (k-1) Z - density Q (k-1) Z) ≤ 100 := by
  have hle := Nat.le_mul_of_pos_left k hd
  have hdr := (Nat.mul_le_mul_left d (Nat.sub_le k 1)).trans hsize
  have hds := hsize.trans (Nat.sub_le_sub_left (Nat.sub_le k 1) (#Q))
  have hdr' := (Nat.mul_le_mul_left d (Nat.sub_le k 1)).trans hds
  let A := Q.powersetCard (k - 1)
  let x := deletionChange Q k d D
  let y := deletionChange Q (k-1) d Z
  have hx : sqMean A x ≤ 1 / 10^88 := by
    apply (disjoint_variance (by omega : 1 ≤ k-1) (by omega : 1 ≤ k)
      (by omega) hds hdr D).trans
    apply le_trans _ hD
    change density Q k D * (1 - density Q k D) ≤ _
    nlinarith [sq_nonneg (density Q k D)]
  have hy : sqMean A y ≤ 1 := by
    apply (disjoint_variance (by omega : 1 ≤ k-1) (by omega : 1 ≤ k-1)
      (by omega) hdr' hdr' Z).trans
    nlinarith [sq_nonneg (mass A Z - 1/2)]
  let cost := fun E => 10^66 * (x E)^2 + (1/10000) * (y E)^2
  have hcost : av A cost < 1 * mass A F := by
    unfold cost
    rw [av_add, av_smul, av_smul]
    change 10^66 * sqMean A x + (1 / 10000) * sqMean A y < 1 * density Q (k-1) F
    linarith
  obtain ⟨E, he, hc⟩ := low_cost cost (fun E => by unfold cost; positivity) _ hcost
  unfold cost at hc
  refine ⟨E, he, ?_, ?_⟩
  · change x E ≤ 1 / 10^33
    nlinarith [sq_nonneg (y E), sq_nonneg (x E - 1 / 10^33)]
  · change y E ≤ 100
    nlinarith [sq_nonneg (x E), sq_nonneg (y E - 100)]

theorem DenseCase.last_weak (b : DenseCase s)
    (hn : ¬ ∀ i ∈ b.Q, pointDensity b.Q b.k b.D i ≤ 1/10^30) :
    ∃ v ∈ b.Q, (∀ i ∈ b.Q, i ≤ v) ∧ 1 / 10^31 ≤ pointDensity b.Q b.k b.D v := by
  push Not at hn
  obtain ⟨i, hi, h⟩ := hn
  let v := b.Q.max' ⟨i, hi⟩
  have hv : v ∈ b.Q := b.Q.max'_mem _
  have hk := b.hk
  refine ⟨v, hv, fun j hj => b.Q.le_max' j hj, ?_⟩
  have h₁ := loss_after_restriction (by omega) b.hs b.size b.uniform b.shifted b.ground
    (Subset.refl b.Q) hi (b.Q.le_max' i hi)
  have h₂ := last_loss_on_full (by omega) b.hs b.size b.ground hv b.F
  have h₃ := b.lower.trans b.tiny
  unfold DenseCase.D at h ⊢
  linarith

private theorem reduce_loss {β b x y z : ℝ} (hs : 10^88 ≤ s) (hd : d = s - 2)
    (hβ : β ≤ 1/10^88) (hx : 1 / 10^31 ≤ x)
    (heq : (s : ℝ) * β = x + ((s : ℝ) - 1) * b)
    (hy : (d : ℝ) * (y - b) ≤ 1 / 10^33)
    (hz : (d : ℝ) * (z - x) ≤ 100) :
    y ≤ β ∧ z + 1 / ((s-1 : ℕ) : ℝ) + 10^35 * y ≤ x + 10^35 * β := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1 : (s : ℝ) ≤ 2 * d := by exact_mod_cast (show s ≤ 2 * d by omega)
  have h2 : (d : ℝ) ≤ ((s-1 : ℕ) : ℝ) := by exact_mod_cast (show d ≤ s-1 by omega)
  have ht : 1 < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hb : b ≤ β := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr ht)).mp
    linarith
  have hgap : 1 / 10^32 ≤ d * (β - b) := by
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hb)]
  have hlo : y ≤ β := (mul_le_mul_iff_right₀ hp).mp (by linarith)
  have hdiv : (d : ℝ) * (1 / ((s-1 : ℕ) : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (hp.trans_le h2)).mpr h2
  exact ⟨hlo, (mul_le_mul_iff_right₀ hp).mp (by linarith)⟩

theorem DenseCase.delete (b : DenseCase s) (hv : v ∈ b.Q) (hmax : ∀ i ∈ b.Q, i ≤ v)
    (hweak : 1 / 10^31 ≤ pointDensity b.Q b.k b.D v) : Nonempty (DenseCase (s-1)) := by
  let Q := b.Q.erase v
  let Z := missingLink b.Q b.k b.F v
  let G := pureLink b.Q b.k b.F v
  let x := pointDensity b.Q b.k b.D v
  let d := s - 2
  have hk := b.hk
  have hl := b.large
  have hq : #Q = b.k * s - 1 := by rw [show Q = _ from rfl, card_erase_of_mem hv, b.size]
  have hm := Nat.mul_le_mul_left b.k (show 3 ≤ s by omega)
  have hd : 1 ≤ d := by unfold d; omega
  have hsize : d * b.k ≤ #Q - b.k := by
    rw [hq, show d = s - 2 from rfl, Nat.sub_mul, Nat.mul_comm s b.k, Nat.two_mul]
    omega
  have heq : (s : ℝ) * b.β = x + ((s : ℝ) - 1) * density Q b.k b.D :=
    vertex_deletion (by omega) (by omega) b.size hv b.D
  have ht : 1 < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hd0 : density Q b.k b.D ≤ b.β := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr ht)).mp
    change 1 / 10^31 ≤ x at hweak
    linarith [b.tiny]
  have hpoint : x = density Q (b.k-1) Z := point_loss hv (by omega) b.ground b.F
  have hlink : x + 10^35 * b.β ≤ 99/100 := b.links v hv
  have hz : density Q (b.k-1) Z ≤ 99/100 := by rw [← hpoint]; linarith [b.pos]
  obtain ⟨E, he, hy, hz'⟩ := select_link_block hk hd hsize (hd0.trans b.tiny) hz
    (F := G) (link_density_sum (W := Q) (erase_subset ..) (by omega) b.F v)
  let W := Q \ E
  obtain ⟨he', hG⟩ := mem_inter.mp he
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp he'
  have hww : W ⊆ b.Q := (sdiff_subset (s := Q) (t := E)).trans (erase_subset ..)
  have hws : #W = b.k * (s - 1) := by
    unfold W
    rw [card_sdiff_of_subset hsub, hq, hcard, Nat.mul_sub, Nat.mul_one]
    omega
  rw [← hpoint] at hz'
  obtain ⟨hβ, hgain⟩ := reduce_loss hl (show d = s - 2 from rfl) b.tiny hweak heq hy hz'
  refine ⟨⟨b.k, b.n, W, b.F, hk, by omega, hws, hww.trans b.ground, b.uniform,
    b.shifted, ?_, ?_, ?_⟩⟩
  · rintro ⟨A, ha, hdis⟩
    apply b.free
    refine adjoin_matching (ι := Fin (s-1)) (by rw [Fintype.card_fin]; omega)
      (mem_inter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv (hsub.trans (erase_subset ..)),
        by rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hsub h)), hcard]; omega⟩,
        (mem_filter.mp hG).2⟩) A (fun j => mem_inter.mpr
          ⟨powersetCard_mono hww (mem_inter.mp (ha j)).1, (mem_inter.mp (ha j)).2⟩) hdis ?_
    intro j
    have hA := (mem_powersetCard.mp (mem_inter.mp (ha j)).1).1
    apply disjoint_insert_left.mpr
    exact ⟨fun h => notMem_erase _ _ (mem_sdiff.mp (hA h)).1,
      disjoint_right.mpr (fun _ h => (mem_sdiff.mp (hA h)).2)⟩
  · apply (Real.sqrt_le_sqrt hβ).trans
    apply b.small.trans
    exact add_le_add le_rfl (one_div_le_one_div_of_le
      (by have h : (0 : ℝ) < ((s-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le ..))) (by norm_num)))
  · intro i hi
    have hi' := loss_after_restriction (by omega) (by omega) hws b.uniform b.shifted
      b.ground hww hi (hmax i (hww hi))
    exact (add_le_add hi' le_rfl).trans (hgain.trans hlink)

end LargeKT
