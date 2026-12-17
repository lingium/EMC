module

public import FixK.Dense
public import FixK.Shift

/-!
# Encoding colors as additional vertices

Adding one color vertex to each edge converts rainbow matchings into ordinary
matchings. The color degrees are the individual family sizes, and the
remaining degrees are sums of the corresponding link sizes.
-/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]
  {C : Finset ι} {V : Finset α} {F : ι → Finset (Finset α)} {k s : ℕ}

def attachColor (i : ι) (E : Finset α) : Finset (ι ⊕ α) :=
  insert (.inl i) (E.image Sum.inr)

def colored (C : Finset ι) (F : ι → Finset (Finset α)) :=
  C.biUnion fun i => (F i).image (attachColor i)

@[simp] theorem color_mem {i j : ι} {E : Finset α} :
    Sum.inl j ∈ attachColor i E ↔ j = i := by simp [attachColor]

@[simp] theorem vertex_mem {i : ι} {x : α} {E : Finset α} :
    Sum.inr x ∈ attachColor i E ↔ x ∈ E := by simp [attachColor]

theorem attach_injective (i : ι) : Function.Injective (attachColor (α := α) i) := by
  intro E G he
  ext v
  rw [← vertex_mem (i := i), he, vertex_mem]

theorem color_unique {i j : ι} {E G : Finset α} (h : attachColor i E = attachColor j G) :
    i = j := color_mem.mp (h ▸ (color_mem.mpr rfl : Sum.inl i ∈ attachColor i E))

theorem card_colored (C : Finset ι) (F : ι → Finset (Finset α)) :
    #(colored C F) = ∑ i ∈ C, #(F i) := by
  rw [colored, card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ (attach_injective i)
  intro i _ j _ hne
  apply disjoint_left.mpr
  intro e hei hej
  obtain ⟨E, -, rfl⟩ := mem_image.mp hei
  obtain ⟨G, -, he⟩ := mem_image.mp hej
  exact hne (color_unique he).symm

theorem mem_colored {e : Finset (ι ⊕ α)} :
    e ∈ colored C F ↔ ∃ i ∈ C, ∃ E ∈ F i, attachColor i E = e :=
  by simp [colored]

theorem color_degree {i : ι} (hi : i ∈ C) :
    degree (colored C F) (.inl i) = #(F i) := by
  have h : {e ∈ colored C F | Sum.inl i ∈ e} = (F i).image (attachColor i) := by
    ext e
    constructor
    · intro h
      obtain ⟨he, hi⟩ := mem_filter.mp h
      obtain ⟨j, -, E, hem, rfl⟩ := mem_colored.mp he
      rw [color_mem.mp hi]
      exact mem_image_of_mem _ hem
    · intro h
      obtain ⟨E, he, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_colored.mpr ⟨i, hi, E, he, rfl⟩, color_mem.mpr rfl⟩
  rw [degree, h, card_image_of_injective _ (attach_injective _)]

theorem vertex_degree (C : Finset ι) (F : ι → Finset (Finset α)) (v : α) :
    degree (colored C F) (.inr v) = ∑ i ∈ C, degree (F i) v := by
  have h : {e ∈ colored C F | Sum.inr v ∈ e} =
      colored C (fun i => (F i).filter fun E => v ∈ E) := by
    ext e
    simp only [mem_filter, mem_colored]
    constructor
    · rintro ⟨⟨i, hi, E, he, rfl⟩, hv⟩
      exact ⟨i, hi, E, ⟨he, vertex_mem.mp hv⟩, rfl⟩
    · rintro ⟨i, hi, E, ⟨he, hv⟩, rfl⟩
      exact ⟨⟨i, hi, E, he, rfl⟩, vertex_mem.mpr hv⟩
  rw [degree, h, card_colored]
  rfl

theorem colored_ground (hF : ∀ i ∈ C, F i ⊆ V.powersetCard k) :
    IsOn (C.image Sum.inl ∪ V.image Sum.inr) (colored C F) := by
  intro e he
  obtain ⟨i, hi, E, hem, rfl⟩ := mem_colored.mp he
  exact insert_subset (mem_union_left _ (mem_image_of_mem _ hi))
    ((image_mono Sum.inr (mem_powersetCard.mp (hF i hi hem)).1).trans (subset_union_right ..))

theorem colored_uniform (hF : ∀ i ∈ C, F i ⊆ V.powersetCard k) :
    IsUniform (k+1) (colored C F) := by
  intro e he
  obtain ⟨i, hi, E, hem, rfl⟩ := mem_colored.mp he
  rw [attachColor, card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inr_injective,
    (mem_powersetCard.mp (hF i hi hem)).2]

theorem one_color : ∀ e ∈ colored C F, #(e ∩ C.image Sum.inl) = 1 := by
  intro e he
  obtain ⟨i, hi, E, -, rfl⟩ := mem_colored.mp he
  have h : attachColor i E ∩ C.image Sum.inl = {Sum.inl i} := by
    ext v
    cases v <;> simp
    rintro rfl
    exact hi
  rw [h, card_singleton]

theorem disjoint_ground (C : Finset ι) (V : Finset α) :
    Disjoint (C.image (Sum.inl : ι → ι ⊕ α)) (V.image Sum.inr) := by
  apply disjoint_left.mpr
  rintro x hx hy
  obtain ⟨_, -, rfl⟩ := mem_image.mp hx
  simp at hy

theorem colored_complete (C : Finset ι) (V : Finset α) (k : ℕ)
    (F : ι → Finset (Finset α)) :
    CompleteOutside (C.image Sum.inl) (V.image Sum.inr) k (colored C F)
      (colored C fun i => V.powersetCard k \ F i) := by
  intro e he hcard hcount
  obtain ⟨x, hx⟩ := card_eq_one.mp hcount
  obtain ⟨he', hx'⟩ := mem_inter.mp (hx.symm ▸ mem_singleton_self x :
    x ∈ e ∩ C.image Sum.inl)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
  let E := V.filter fun v => Sum.inr v ∈ e
  have hrep : attachColor i E = e := by
    ext y
    cases y with
    | inl j =>
      rw [color_mem]
      constructor
      · rintro rfl
        exact he'
      · intro hj
        have hc := (mem_union.mp (he hj)).resolve_right (by simp)
        have hmem := mem_inter.mpr ⟨hj, hc⟩
        rw [hx, mem_singleton] at hmem
        exact Sum.inl.inj hmem
    | inr v =>
      rw [vertex_mem, show E = V.filter _ from rfl, mem_filter]
      exact ⟨And.right, fun hv => ⟨by simpa using he hv, hv⟩⟩
  have hsize : #E = k := by
    rw [← hrep, attachColor, card_insert_of_notMem (by simp),
      card_image_of_injective _ Sum.inr_injective] at hcard
    omega
  by_cases h : E ∈ F i
  · exact Or.inl (mem_colored.mpr ⟨i, hi, E, h, hrep⟩)
  · exact Or.inr (mem_colored.mpr ⟨i, hi, E, mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨filter_subset _ _, hsize⟩, h⟩, hrep⟩)

/-- A matching with as many edges as colors uses every color. -/
theorem rainbow_of_colored {M : Finset (Finset (ι ⊕ α))}
    (hm : M ⊆ colored C F) (hp : IsMatching M) (hc : #M = #C) :
    ∃ A : ι → Finset α, (∀ i ∈ C, A i ∈ F i) ∧
      ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (A i) (A j) := by
  classical
  have h (i : ι) (hi : i ∈ C) : ∃ E ∈ F i, attachColor i E ∈ M := by
    by_contra! hno
    let Z := (C.image (Sum.inl : ι → ι ⊕ α)).erase (.inl i)
    have hsmall : #Z < #C := by
      unfold Z
      exact (card_erase_lt_of_mem (mem_image_of_mem _ hi)).trans_eq
        (card_image_of_injective _ Sum.inl_injective)
    apply hsmall.not_ge
    rw [← hc]
    apply hp.card_le_of_hitting_set
    intro e he
    obtain ⟨j, hj, E, he', rfl⟩ := mem_colored.mp (hm he)
    have hne : j ≠ i := by
      rintro rfl
      exact hno E he' he
    exact ⟨Sum.inl j, color_mem.mpr rfl,
      mem_erase.mpr ⟨fun heq => hne (Sum.inl.inj heq), mem_image_of_mem _ hj⟩⟩
  choose! A hA hM using h
  refine ⟨A, hA, ?_⟩
  intro i hi j hj hne
  have hd := hp (hM i hi) (hM j hj) (fun h => hne (color_unique h))
  exact disjoint_left.mpr fun v hv hv' =>
    disjoint_left.mp hd (vertex_mem.mpr hv) (vertex_mem.mpr hv')

/-- Completion with the assumptions written directly for the input families. -/
theorem dense_rainbow {p : ℕ} (hk : 1 ≤ k) (hp : 0 < p) (hs : 4*(k+1) ≤ s)
    (hC : #C = s) (hV : k*s ≤ #V) (hcap : #V ≤ (k+1)*s)
    (hF : ∀ i ∈ C, F i ⊆ V.powersetCard k)
    (havg : denseConstant k p * (∑ i ∈ C, #(V.powersetCard k \ F i)) ≤ s^(k+1))
    (hcol : ∀ i ∈ C, s^k ≤ p * #(F i))
    (hvert : ∀ v ∈ V, s^k ≤ p * ∑ i ∈ C, degree (F i) v) :
    ∃ A : ι → Finset α, (∀ i ∈ C, A i ∈ F i) ∧
      ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (A i) (A j) := by
  have hcv : #(V.image (Sum.inr : α → ι ⊕ α)) = #V :=
    card_image_of_injective _ Sum.inr_injective
  have hcc : #(C.image (Sum.inl : ι → ι ⊕ α)) = s :=
    (card_image_of_injective _ Sum.inl_injective).trans hC
  have hd : ∀ i ∈ C, V.powersetCard k \ F i ⊆ V.powersetCard k := fun _ _ => sdiff_subset
  have hmin : ∀ x ∈ C.image Sum.inl ∪ V.image Sum.inr, s^k ≤ p * degree (colored C F) x := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rw [color_degree hi]
      exact hcol i hi
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      rw [vertex_degree]
      exact hvert v hv
  obtain ⟨M, hm, hp, hsize⟩ := dense_completion hk hp hs (disjoint_ground C V) hcc
    (hV.trans_eq hcv.symm) (hcv.le.trans hcap) (colored_ground hF) (colored_uniform hF)
    one_color (colored_complete C V k F) (colored_uniform hd)
    (by rw [card_colored]; exact havg) hmin
  exact rainbow_of_colored hm hp (hsize.trans hC.symm)

/-- The direct `Fin s` formulation used by the fixed-rank theorem. -/
theorem dense_hasRainbow {n p : ℕ} {G : Fin s → LargeKT.Family} (hk : 1 ≤ k)
    (hp : 0 < p) (hs : 4*(k+1) ≤ s) (hn : k*s ≤ n) (hcap : n ≤ (k+1)*s)
    (hG : ∀ i, G i ⊆ LargeKT.slice n k)
    (havg : denseConstant k p * (∑ i, #(LargeKT.slice n k \ G i)) ≤ s^(k+1))
    (hcol : ∀ i, s^k ≤ p * #(G i))
    (hvert : ∀ v < n, s^k ≤ p * ∑ i, degree (G i) v) :
    HasRainbow G := by
  obtain ⟨A, ha, hd⟩ := dense_rainbow hk hp hs (card_fin s)
    (hn.trans_eq (card_range n).symm) ((card_range n).le.trans hcap)
    (fun i _ => hG i) havg (fun i _ => hcol i) (fun v hv => hvert _ (mem_range.mp hv))
  exact ⟨A, fun i => ha i (mem_univ _), fun _ _ h => hd _ (mem_univ _) _ (mem_univ _) h⟩

end FixK
