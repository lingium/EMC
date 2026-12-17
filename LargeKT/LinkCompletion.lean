module

public import LargeKT.Rare
public import LargeKT.NearClique

/-! Assembling actual tail edges and nested one-head links. -/

@[expose] public section

open Finset

namespace LargeKT

variable {F : Family} {U V : Edge} {q k s t p i : ℕ}

def SlackLink (η : ℝ) (K : ℕ) : Prop :=
  ∀ {k s i : ℕ} {W : Edge} {F : Family}, K ≤ k → K ≤ s →
    4 * ((k - 1) * s) + s ≤ 4 * #W → Shifted F → (∀ x ∈ W, i < x) →
    density W (k - 1) (missingLink W k F i) ≤ η → HasMatching (pureLink W k F i) s

theorem attach_heads (hs : Shifted F) (hv : ∀ x ∈ V, i < x) (hp : p + q ≤ i + 1)
    {A : Fin q → Edge} (ha : ∀ j, A j ∈ pureLink V k F i)
    (hd : Pairwise (fun l j => Disjoint (A l) (A j))) :
    (∀ j, insert (p + j.val) (A j) ∈ F) ∧
    Pairwise (fun l j => Disjoint (insert (p + l.val) (A l)) (insert (p + j.val) (A j))) := by
  have hsub (j) := (mem_powersetCard.mp (mem_filter.mp (ha j)).1).1
  have havoid (j : Fin q) (x : ℕ) (hx : x ≤ i) : x ∉ A j :=
    fun h => (hv _ (hsub j h)).not_ge hx
  constructor
  · intro j
    exact shifted_link_mem hs (by omega) (havoid j _ (by omega)) (havoid j _ le_rfl)
      (mem_filter.mp (ha j)).2
  · intro l j hlj
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, havoid _ _ (by omega), hd hlj⟩
    intro h
    exact hlj (Fin.ext (Nat.add_left_cancel
      ((mem_insert.mp h).resolve_right (havoid _ _ (by omega)))))

theorem blocked_completion (hk : 2 ≤ k) (ht : q + s = t) (hs : Shifted F)
    (hf : ¬ HasMatching F t) (hu : ∀ x ∈ U, s - 1 < x)
    {A : Fin q → Edge} (ha : ∀ j, A j ∈ F)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hr : ∀ i, Disjoint (A i) (range s ∪ U)) :
    ¬ HasMatching (pureLink U k F (s - 1)) s := by
  rintro ⟨B, hb, hd'⟩
  obtain ⟨h1, h2⟩ := attach_heads (p := 0) hs hu (by omega) hb hd'
  apply hf
  apply join_matchings (k := k) ht A ha hd hr
  refine ⟨fun j => insert (0 + j.val) (B j), ?_, h2⟩
  intro j
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (mem_filter.mp (hb j)).1
  refine mem_inter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, h1 j⟩
  · exact insert_subset (mem_union_left _ (mem_range.mpr (by omega)))
      (hsub.trans (subset_union_right ..))
  · have hj : 0 + j.val ∉ B j := by
      intro h
      have := hu _ (hsub h)
      omega
    rw [card_insert_of_notMem hj, hcard]
    omega

/-- Two kinds of actual configurations suffice. Either remove q free tail edges
or allocate q disjoint links to the last q heads. -/
theorem blocks_force_link_failure (hk : 2 ≤ k) (ht : q + s = t) (hs : Shifted F)
    (hf : ¬ HasMatching F t) (hv : ∀ x ∈ V, t - 1 < x) (hu : U ⊆ V)
    {A : Fin q → Edge} (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hr : ∀ i, Disjoint (A i) U)
    (ha : (∀ j, A j ∈ V.powersetCard k ∩ F) ∨
      (∀ j, A j ∈ pureLink V k F (t - 1))) :
    ¬ HasMatching (pureLink U k F (s - 1)) s := by
  have hU (x) (hx : x ∈ U) : s - 1 < x := by
    have := hv x (hu hx)
    omega
  have hsep {E : Edge} (he : E ⊆ V) : Disjoint E (range s) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have := hv x (he hx)
    exact (mem_range.mp hx').not_ge (by omega)
  rcases ha with ha | ha
  · refine blocked_completion hk ht hs hf hU (fun j => (mem_inter.mp (ha j)).2)
      hd (fun i => disjoint_union_right.mpr ⟨?_, hr i⟩)
    exact hsep (mem_powersetCard.mp (mem_inter.mp (ha i)).1).1
  · obtain ⟨h₁, h₂⟩ := attach_heads (p := s) hs hv (by omega) ha hd
    apply blocked_completion hk ht hs hf hU h₁ h₂
    intro j
    refine disjoint_insert_left.mpr ⟨?_, disjoint_union_right.mpr ⟨?_, hr j⟩⟩
    · intro h
      rcases mem_union.mp h with h | h
      · exact (mem_range.mp h).not_ge (by omega)
      · have := hv _ (hu h)
        omega
    · exact hsep (mem_powersetCard.mp (mem_filter.mp (ha j)).1).1

/-- The conditions needed to use ordinary link blocks or the rare tail lemma. -/
theorem remaining_link_obstruction {d : ℕ} {a δ ε : ℝ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (ha : 0 < a) (ht : q + s = t) (hs : Shifted F) (hf : ¬ HasMatching F t)
    (hv : ∀ x ∈ V, t - 1 < x) (hsize : d * k + k + q * k ≤ #V)
    (hδ : δ ≤ 1/4) (hε : 0 < ε) (he : 288 * (δ + δ^2) ≤ (ε^2 / 16)^3)
    (hd' : 1 / (d : ℝ)^2 ≤ ε^2 / 16)
    (hc : 5000 * a^2 * d + (q : ℝ) * (21 / 20) ≤
      d * density V (k - 1) (pureLink V k F (t-1)) ∨
      (4 * a^2 * d + q * ε ≤ d * density V k F ∧
      d * density V k F + q * ε ≤ d * δ ∧
      2 * (a * d * density V (k-1) (pureLink V k F (t-1)) + q) ≤ a * d * δ)) :
    ∃ U ⊆ V, #V ≤ #U + q * k ∧
      a * d * (density U (k-1) (missingLink U k F (s-1)) -
        density V (k-1) (missingLink V k F (s-1))) ≤ q ∧
      ¬ HasMatching (pureLink U k F (s-1)) s := by
  let G := pureLink V k F (t-1)
  let Z := missingLink V k F (s-1)
  have hrestrict {U : Edge} (hu : U ⊆ V) :
      density U (k-1) (missingLink U k F (s-1)) = density U (k-1) Z := by
    unfold Z density mass
    rw [link_restrict_missing hu, link_restrict_missing (Subset.refl U)]
  rcases hc with hc | ⟨hlo, hhi, hpivot⟩
  · have hsize' : d * (k-1) + (k-1) + (q-1) * (k-1) ≤ #V :=
      (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.sub_le ..))
        (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))).trans hsize
    have hc' := (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le q 1)) (by norm_num : (0 : ℝ) ≤ 21 / 20))).trans hc
    obtain ⟨U, hu, hcard, _, hl, A, hA, hdis, hrem⟩ :=
      select_blocks (G := G) q (by omega : 1 ≤ k-1) le_rfl hd hsize' ha hc' Z Z
    refine ⟨U, hu, hcard.symm.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _),
      ?_, blocks_force_link_failure hk ht hs hf hv hu hdis hrem
        (.inr fun j => (mem_inter.mp (hA j)).2)⟩
    rwa [hrestrict hu]
  · obtain ⟨U, hu, hcard, hl, A, hA, hdis, hrem⟩ :=
      rare_matching q hk hd hδ hε he hd' ha hs hv (Subset.refl V) hsize hlo hhi hpivot Z
    refine ⟨U, hu, hcard.symm.le, ?_, blocks_force_link_failure hk ht hs hf hv hu hdis hrem
      (.inl hA)⟩
    rwa [hrestrict hu]

end LargeKT
