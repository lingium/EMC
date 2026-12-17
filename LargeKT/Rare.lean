module

public import LargeKT.Links
public import LargeKT.LinearEnergy

/-! Successive deletion of actual edges from a low-degree tail. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q V : Edge} {k d i : ℕ} {F Y Z : Family} {δ ε a : ℝ}

theorem rare_change (hk : 2 ≤ k) (hd : 1 ≤ d) (hsize : d * k ≤ #Q - k)
    (hδ : δ ≤ 1/4) (he : 288 * (δ + δ^2) ≤ (ε^2 / 16)^3)
    (hd' : 1 / (d : ℝ)^2 ≤ ε^2 / 16)
    (hdeg : ∀ i ∈ Q, pointDensity Q k F i ≤ δ) (hb : density Q k F ≤ δ) :
    sqMean (Q.powersetCard k) (deletionChange Q k d F) ≤ ε^2 / 4 * density Q k F := by
  have hl := Nat.le_mul_of_pos_left k hd
  have hq : 2*k ≤ #Q := by omega
  let S := Q.powersetCard k
  let β := density Q k F
  have hβ : 0 ≤ β := mass_nonneg ..
  have hL : sqMean S (linearPart Q k F) ≤ ε^2 / 16 * β := by
    have h1 := linearPart_energy_bound hk hq F hdeg hb
    have h2 : 288 * (β + δ^2) ≤ (ε^2 / 16)^3 := by
      exact le_trans (by dsimp only [β]; linarith) he
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hβ 3)
    have h4 : (sqMean S (linearPart Q k F))^3 ≤ (ε^2 / 16 * β)^3 := by
      apply h1.trans
      rw [mul_pow]
      exact le_trans (le_of_eq (by unfold β density; ring)) h3
    by_contra! h
    exact h4.not_gt (pow_lt_pow_left₀ h (by positivity) (by decide))
  have hD : β / (d : ℝ)^2 ≤ ε^2 / 16 * β := by
    simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hd' hβ
  have hv := low_degree_variance hk hd hsize (F := F)
    (fun i hi => (hdeg i hi).trans hδ) (hb.trans hδ)
  have hsame : sqMean S (deletionChange Q k d F) =
      sqMean S (kernel Q k d (centered S F)) := by
    apply av_congr
    intro D hdD
    have hn := slice_nonempty (show k ≤ #(Q \ D) by rw [complement_size hdD]; omega)
    dsimp only [kernel, deletionChange, density, S]
    unfold centered
    rw [av_sub, av_indicator, av_const hn]
  rw [show Q.powersetCard k = S from rfl, hsame]
  apply hv.trans
  change 2 * (sqMean S (linearPart Q k F) + β / (d : ℝ)^2) ≤ ε^2 / 4 * β
  linarith

theorem select_rare (hk : 2 ≤ k) (hd : 1 ≤ d) (hsize : d * k ≤ #Q - k)
    (hδ : δ ≤ 1/4) (hε : 0 < ε) (he : 288 * (δ + δ^2) ≤ (ε^2 / 16)^3)
    (hd' : 1 / (d : ℝ)^2 ≤ ε^2 / 16)
    (hdeg : ∀ i ∈ Q, pointDensity Q k F i ≤ δ) (hb : density Q k F ≤ δ)
    (ha : 0 < a) (ha' : 4 * a^2 ≤ density Q k F) (Y Z : Family) :
    ∃ E ∈ Q.powersetCard k ∩ F,
      |deletionChange Q k d F E| ≤ ε ∧
      a * deletionChange Q (k-1) d Y E ≤ 1 ∧ a * deletionChange Q (k-1) d Z E ≤ 1 := by
  have hl := Nat.le_mul_of_pos_left k hd
  let A := Q.powersetCard k
  let D := deletionChange Q k d F
  let U := deletionChange Q (k - 1) d Y
  let W := deletionChange Q (k - 1) d Z
  let β := density Q k F
  have hD : sqMean A D ≤ ε^2 / 4 * β := rare_change hk hd hsize hδ he hd' hdeg hb
  have bound (G : Family) : sqMean A (deletionChange Q (k - 1) d G) ≤ 1 := by
    apply (disjoint_variance (Q := Q) (r := k) (s := k-1) (d := d)
      (by omega) (by omega) (by omega)
      ((Nat.mul_le_mul_left d (Nat.sub_le ..)).trans hsize) (by omega) G).trans
    nlinarith [sq_nonneg (mass (Q.powersetCard (k-1)) G - 1/2)]
  let score := fun E => (D E)^2 + ε^2 * a^2 * ((U E)^2 + (W E)^2)
  have hc : av A score < ε^2 * β := by
    unfold score
    rw [av_add, av_smul, av_add]
    change sqMean A D + ε^2 * a^2 * (sqMean A U + sqMean A W) < ε^2 * β
    have hu : sqMean A U ≤ 1 := bound Y
    have hw : sqMean A W ≤ 1 := bound Z
    change 4 * a^2 ≤ β at ha'
    linarith [mul_le_mul_of_nonneg_left (add_le_add hu hw) (by positivity : 0 ≤ ε^2 * a^2),
      mul_le_mul_of_nonneg_left ha' (sq_nonneg ε), mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos ha)]
  obtain ⟨E, hE, hc'⟩ := low_cost (A := A) (G := F) score
    (fun E => by unfold score; positivity) (ε^2) hc
  unfold score at hc'
  have h1 : 0 ≤ ε^2 * a^2 * ((U E)^2 + (W E)^2) := by positivity
  have h2 : (a * U E)^2 + (a * W E)^2 ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hε)).mp
    linarith [sq_nonneg (D E)]
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · change |D E| ≤ ε
    rw [← abs_of_pos hε, ← sq_le_sq]
    nlinarith
  · change a * U E ≤ 1
    nlinarith [sq_nonneg (a * W E), sq_nonneg (a * U E - 1)]
  · change a * W E ≤ 1
    nlinarith [sq_nonneg (a * U E), sq_nonneg (a * W E - 1)]

/-- An earlier head dominates every vertex degree of the remaining tail.
Its pure link and one other link are tracked throughout the selection. -/
theorem rare_matching (q : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hδ : δ ≤ 1/4) (hε : 0 < ε) (he : 288 * (δ + δ^2) ≤ (ε^2 / 16)^3)
    (hd' : 1 / (d : ℝ)^2 ≤ ε^2 / 16) (ha : 0 < a) (hs : Shifted F)
    (hi : ∀ x ∈ V, i < x) (hw : Q ⊆ V) (hsize : d * k + k + q * k ≤ #Q)
    (hlo : 4 * a^2 * d + q * ε ≤ d * density Q k F)
    (hhi : d * density Q k F + q * ε ≤ d * δ)
    (hpivot : 2 * (a * d * density Q (k-1) (pureLink V k F i) + q) ≤ a * d * δ)
    (Z : Family) :
    ∃ U ⊆ Q, #U + q * k = #Q ∧
      a * d * (density U (k - 1) Z - density Q (k - 1) Z) ≤ q ∧
      ∃ A : Fin q → Edge, (∀ j, A j ∈ Q.powersetCard k ∩ F) ∧
        Pairwise (fun l j => Disjoint (A l) (A j)) ∧ ∀ j, Disjoint (A j) U := by
  induction q generalizing Q with
  | zero => exact ⟨Q, Subset.refl _, by simp, by simp, Fin.elim0, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ q ih =>
    rw [Nat.succ_mul] at hsize
    rw [Nat.cast_succ] at hlo hhi hpivot
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hx := mul_nonneg hq hε.le
    have hhi' : density Q k F ≤ δ := (mul_le_mul_iff_right₀ hdpos).mp (by linarith)
    have hlo' : 4 * a^2 ≤ density Q k F := (mul_le_mul_iff_left₀ hdpos).mp (by linarith)
    have hdeg (j : ℕ) (hj : j ∈ Q) : pointDensity Q k F j ≤ δ := by
      have hk' := Nat.le_mul_of_pos_left k hd
      apply (point_link_control hk (by omega) hs hw hi hj).trans
      apply (mul_le_mul_iff_right₀ (mul_pos ha hdpos)).mp
      linarith
    obtain ⟨E, hE, hD, hY, hZ⟩ := select_rare hk hd (by omega : d * k ≤ #Q - k)
      hδ hε he hd' hdeg hhi' ha hlo' (pureLink V k F i) Z
    obtain ⟨hes, hec⟩ := mem_powersetCard.mp (mem_inter.mp hE).1
    have hcard := card_sdiff_add_card_eq_card hes
    rw [hec] at hcard
    unfold deletionChange at hD hY hZ
    obtain ⟨hdlo, hdhi⟩ := abs_le.mp hD
    obtain ⟨U, hu, hcount, hloss, A, hA, hdis, hrem⟩ := ih (Q := Q \ E)
      ((sdiff_subset ..).trans hw) (by omega) (by linarith) (by linarith) (by linarith)
    have hEA (j : Fin q) : Disjoint E (A j) := by
      have hsub := (mem_powersetCard.mp (mem_inter.mp (hA j)).1).1
      exact disjoint_right.mpr (fun _ h => (mem_sdiff.mp (hsub h)).2)
    refine ⟨U, hu.trans (sdiff_subset ..), by rw [Nat.succ_mul]; omega,
      by rw [Nat.cast_succ]; linarith, Fin.cons (α := fun _ => Edge) E A, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hE
      | succ j =>
        obtain ⟨h1, h2⟩ := mem_inter.mp (hA j)
        exact mem_inter.mpr ⟨powersetCard_mono (sdiff_subset ..) h1, h2⟩
    · intro l j h
      cases l using Fin.cases <;> cases j using Fin.cases
      · exact (h rfl).elim
      · exact hEA _
      · exact (hEA _).symm
      · exact hdis (fun he => h (congrArg Fin.succ he))
    · intro j
      cases j using Fin.cases with
      | zero => exact disjoint_right.mpr (fun _ h => (mem_sdiff.mp (hu h)).2)
      | succ j => exact hrem j

end

end LargeKT
