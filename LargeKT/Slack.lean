module

public import LargeKT.Links
public import LargeKT.NearClique

/-!
# Dense completion with surplus vertices

Relabel the ground as an initial segment, compress the family and extend it.
Compare the edge counts before and after the last required vertex. With surplus
vertices, a sparse final link is incompatible with high overall density.
-/

@[expose] public section

open Finset

namespace LargeKT

variable {k s n v : ℕ} {W : Edge} {F : Family}

/-- With at least `s/4` surplus vertices, at least one fifth of all edges meet the final
interval. -/
private theorem slack_growth (hk : 1 ≤ k) (hv : v + 1 = k * s)
    (hslack : 4 * (k * s) + s ≤ 4 * n) :
    v.choose k ≤ 4 * (n.choose k - v.choose k) := by
  have hvn : v ≤ n := by omega
  have hl : (n - v) * v.choose (k - 1) ≤ n.choose k - v.choose k := by
    clear hslack
    induction n, hvn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h1 := Nat.choose_le_choose (k - 1) hm
      have h2 := Nat.choose_le_choose k hm
      rw [show m + 1 - v = m - v + 1 by omega, Nat.add_mul, Nat.one_mul, pascal m hk]
      omega
  have hlen : s ≤ 4 * (n - v) := by omega
  have hwidth : v - (k - 1) ≤ k * (4 * (n - v)) := by
    have hh := Nat.mul_le_mul_left k hlen
    omega
  have heq := Nat.choose_succ_right_eq v (k - 1)
  rw [Nat.sub_add_cancel hk] at heq
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    _ = v.choose (k - 1) * (v - (k - 1)) := heq
    _ ≤ v.choose (k - 1) * (k * (4 * (n - v))) := Nat.mul_le_mul_left _ hwidth
    _ = 4 * ((n - v) * v.choose (k - 1)) * k := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hl)

/-- The last required vertex has a link of positive density. Its density controls every
later layer. -/
private theorem slack_final_link (hk : 1 ≤ k) (hkv : k ≤ v) (hv : v + 1 = k * s)
    (hslack : 4 * (k * s) + s ≤ 4 * n) (hf : F ⊆ slice n k) (hs : Shifted F)
    (hmiss : density (range n) k (slice n k \ F) ≤ 1 / 100) :
    v.choose (k - 1) < 10 * #(lastLink F v k) := by
  have hvn : v ≤ n := by omega
  have hN := Nat.choose_pos (k := k) (n := n) (by omega)
  have hm : 100 * #(slice n k \ F) ≤ n.choose k := by
    change mass (slice n k) (slice n k \ F) ≤ 1 / 100 at hmiss
    rw [mass, inter_eq_right.mpr (sdiff_subset ..), card_slice,
      div_le_div_iff₀ (Nat.cast_pos.mpr hN) (by norm_num), one_mul, mul_comm] at hmiss
    exact_mod_cast hmiss
  by_contra! hweak
  have houter := outer_layers hs hk ((Nat.sub_le _ _).trans hkv) hvn
  rw [inter_eq_right.mpr hf] at houter
  have he := card_le_card (inter_subset_left (s₁ := slice v k) (s₂ := F))
  rw [card_slice] at he
  have hsum : 10 * #F ≤ 10 * v.choose k + (n.choose k - v.choose k) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show k - 1 ≤ v by omega))
    rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (n.choose k - v.choose k)]
    refine (Nat.mul_le_mul_left 10 houter).trans ?_
    rw [Nat.mul_add, ← Nat.mul_assoc 10 (#(lastLink F v k))]
    exact Nat.add_le_add (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ he))
      (Nat.mul_le_mul_right _ hweak)
  have htot := card_sdiff_add_card_eq_card hf
  rw [card_slice] at htot
  have hlarge := slack_growth hk hv hslack
  omega

/-- Relabel and extend a family without the prescribed matching on an arbitrary remaining
ground to a shifted family with the same restriction on an initial segment of equal
size. -/
private theorem relabel_shifted_free (hf : F ⊆ W.powersetCard k)
    (hfree : ¬ HasMatching F s) :
    ∃ G : Family, G ⊆ slice (#W) k ∧ Shifted G ∧ ¬ HasMatching G s ∧ #F ≤ #G := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq W (range #W) (card_range _).symm
  let G := F.image (map e.toEmbedding)
  have hg : G ⊆ slice (#W) k := by
    intro E hE
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hE
    obtain ⟨ha, hr⟩ := mem_powersetCard.mp (hf hA)
    exact mem_slice.mpr ⟨(map_subset_map.mpr ha).trans_eq he, (card_map ..).trans hr⟩
  have heq : #G = #F := card_image_of_injective _ (map_injective _)
  have hgf : ¬ HasMatching G s := by
    rintro ⟨A, ha, hd⟩
    have hh (j : Fin s) : ∃ E ∈ F, E.map e.toEmbedding = A j := mem_image.mp (ha j)
    choose E hE hmap using hh
    apply hfree
    refine ⟨E, hE, ?_⟩
    intro i j hij
    exact (disjoint_map e.toEmbedding).mp (by rw [hmap, hmap]; exact hd hij)
  obtain ⟨G', hg', hfree', hcard, hs, _⟩ := shifted_saturated_extension hg hgf
  exact ⟨G', hg', hs, hfree', heq.symm.trans_le hcard⟩


/-- With a fixed proportion of surplus vertices, dense completion for a single family needs
no prescribed link bound. This version applies to arbitrary grounds and uniform
families. -/
theorem matching_with_slack_of_dense_completion (h : DenseCompletion) :
    ∃ (η : ℝ) (K : ℕ), 0 < η ∧ ∀ {k s : ℕ} {W : Edge} {F : Family},
      K ≤ k → K ≤ s → 4 * (k * s) + s ≤ 4 * #W → F ⊆ W.powersetCard k →
      density W k (W.powersetCard k \ F) ≤ η → HasMatching F s := by
  obtain ⟨η, K, hη, hd⟩ := h
  refine ⟨min η (1 / 100), max K 2, lt_min hη (by norm_num), ?_⟩
  intro k s W F hk hs hslack hf hmiss
  by_contra hfree
  obtain ⟨G, hg, hshift, hgf, hcard⟩ := relabel_shifted_free hf hfree
  let N := #W
  let v := k * s - 1
  have hks : 2 * k ≤ k * s := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left k (by omega)
  have hv : v + 1 = k * s := by unfold v; omega
  have hvN : v < N := by unfold N; omega
  have hkv : k ≤ v := by omega
  have hcount : #(slice N k \ G) ≤ #(W.powersetCard k \ F) := by
    have h1 := card_sdiff_add_card_eq_card hf
    have h2 := card_sdiff_add_card_eq_card hg
    rw [card_powersetCard] at h1
    rw [card_slice] at h2
    unfold N
    omega
  have hm : density (range N) k (slice N k \ G) ≤ min η (1 / 100) := by
    refine le_trans ?_ hmiss
    change mass (slice N k) _ ≤ mass (W.powersetCard k) _
    rw [mass, mass, inter_eq_right.mpr (sdiff_subset ..), inter_eq_right.mpr (sdiff_subset ..),
      card_slice, card_powersetCard]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (Nat.cast_nonneg _)
  have hstrong := slack_final_link (by omega : 1 ≤ k) hkv hv hslack hg hshift
    (hm.trans (min_le_right ..))
  have hl : density (range v) (k - 1) (missingLink (range v) k G v) ≤ 19 / 20 :=
    (protected_link (by omega) hstrong).le.trans (by norm_num)
  let c : DenseObstruction := ⟨k, s, N, v, range v, G, hvN, Subset.refl _,
    by rw [card_range, hv], hg, hshift, fun hmatch => hgf (hmatch.mono inter_subset_right), hl⟩
  have hinner : c.innerDefect ≤ η :=
    (missing_initial hshift hkv hvN.le).trans (hm.trans (min_le_left ..))
  exact (hd c (le_trans (le_max_left ..) hk) (le_trans (le_max_left ..) hs)).not_ge hinner

/-- A dense pure link in the tail supplies `s` disjoint blocks. -/
theorem slack_of_dense_completion (h : DenseCompletion) :
    ∃ (η : ℝ) (K : ℕ), 0 < η ∧ ∀ {k s i : ℕ} {W : Edge} {F : Family},
      K ≤ k → K ≤ s → 4 * ((k - 1) * s) + s ≤ 4 * #W → Shifted F →
      (∀ x ∈ W, i < x) → density W (k - 1) (missingLink W k F i) ≤ η →
      HasMatching (pureLink W k F i) s := by
  obtain ⟨η, K, hη, hm⟩ := matching_with_slack_of_dense_completion h
  refine ⟨η, K + 1, hη, ?_⟩
  intro k s i W F hk hs hslack _ _ hmiss
  have he : W.powersetCard (k - 1) \ pureLink W k F i = missingLink W k F i := by
    ext A
    simp only [pureLink, missingLink, mem_sdiff, mem_filter]
    grind
  exact hm (by omega : K ≤ k - 1) (by omega : K ≤ s) hslack
    (show pureLink W k F i ⊆ W.powersetCard (k - 1) from filter_subset ..) (by rwa [he])

end LargeKT

