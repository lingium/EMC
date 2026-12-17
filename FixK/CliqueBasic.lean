module

public import FixK.DenseColor

/-!
# Complete colored hypergraphs

Uniform bounds for total degrees on nested grounds let us choose a dense
core using the full degrees of the colored family.
-/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]
  {C C' : Finset ι} {V U : Finset α} {F : ι → Finset (Finset α)} {k t s n : ℕ}

def allRows (C : Finset ι) (V : Finset α) (k : ℕ) := colored C fun _ => V.powersetCard k

theorem allRows_size (C : Finset ι) (V : Finset α) (k : ℕ) :
    #(allRows C V k) = #C * (#V).choose k := by simp [allRows, card_colored]

theorem colored_subset (hF : ∀ i ∈ C, F i ⊆ V.powersetCard k) :
    colored C F ⊆ allRows C V k := by
  intro e he
  obtain ⟨i, hi, E, hE, rfl⟩ := mem_colored.mp he
  exact mem_colored.mpr ⟨i, hi, E, hF i hi hE, rfl⟩

theorem allRows_mono (hC : C' ⊆ C) (hV : U ⊆ V) :
    allRows C' U k ⊆ allRows C V k := by
  intro e he
  obtain ⟨i, hi, E, hE, rfl⟩ := mem_colored.mp he
  exact mem_colored.mpr ⟨i, hC hi, E, powersetCard_mono hV hE, rfl⟩

theorem allRows_uniform : IsUniform (k+1) (allRows C V k) :=
  colored_uniform (V := V) fun _ _ => Subset.rfl

theorem allRows_ground : IsOn (C.image Sum.inl ∪ V.image Sum.inr) (allRows C V k) :=
  colored_ground (k := k) fun _ _ => Subset.rfl

theorem allRows_full (H : Finset (Finset (ι ⊕ α))) :
    CompleteOutside (C.image Sum.inl) (V.image Sum.inr) k
      (allRows C V k ∩ H) (allRows C V k \ H) := by
  intro e he hsize hcolor
  have hall : e ∈ allRows C V k := by
    rcases colored_complete C V k (fun _ => V.powersetCard k) _ he hsize hcolor with h | h
    · exact h
    obtain ⟨i, -, E, hE, -⟩ := mem_colored.mp h
    exact ((mem_sdiff.mp hE).2 (mem_sdiff.mp hE).1).elim
  exact (Classical.em (e ∈ H)).imp (fun h => mem_inter.mpr ⟨hall, h⟩)
    (fun h => mem_sdiff.mpr ⟨hall, h⟩)

theorem allRows_vertex (C : Finset ι) (hk : 1 ≤ k) {v : α} (hv : v ∈ V) :
    degree (allRows C V k) (.inr v) = #C * (#V-1).choose (k-1) := by
  have he : degree (V.powersetCard k) v = (#V-1).choose (k-1) := by
    simpa [degree] using card_filter_powersetCard_subset {v} V k (by simpa) (by simpa)
  simp only [allRows, vertex_degree, he, sum_const, smul_eq_mul]

theorem balanced_degree (hk : 1 ≤ k) (hs : 0 < s) :
    s * (k*s-1).choose (k-1) = (k*s).choose k := by
  have he := Nat.add_one_mul_choose_eq (k*s-1) (k-1)
  rw [Nat.sub_add_cancel (Nat.mul_pos hk hs), Nat.sub_add_cancel hk] at he
  rw [mul_assoc, mul_comm _ k] at he
  exact Nat.eq_of_mul_eq_mul_left hk he

theorem allRows_degree_upper (hk : 1 ≤ k) (ht : 0 < t)
    (hC : #C = t) (hV : #V = n) (hn : k*t ≤ n)
    {x : ι ⊕ α} (hx : x ∈ C.image Sum.inl ∪ V.image Sum.inr) :
    degree (allRows C V k) x ≤ n.choose k := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [allRows, color_degree hi, card_powersetCard, hV]
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  rw [allRows_vertex C hk hv, hC, hV]
  have he := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel ((Nat.mul_pos hk ht).trans_le hn), Nat.sub_add_cancel hk] at he
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [← mul_assoc, mul_comm k (n.choose k), ← he]
  exact Nat.mul_le_mul_right _ hn

theorem allRows_degree_lower (hk : 1 ≤ k) (hs : 0 < s)
    (hC : s ≤ #C) (hV : k*s ≤ #V)
    {x : ι ⊕ α} (hx : x ∈ C.image Sum.inl ∪ V.image Sum.inr) :
    (k*s).choose k ≤ degree (allRows C V k) x := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [allRows, color_degree hi, card_powersetCard]
    exact Nat.choose_le_choose k hV
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  rw [allRows_vertex C hk hv, ← balanced_degree hk hs]
  exact Nat.mul_le_mul hC (Nat.choose_le_choose _ (Nat.sub_le_sub_right hV 1))

theorem outside_hits {e : Finset (ι ⊕ α)} (he : e ∈ allRows C V k)
    (hu : e ∉ allRows C U k) : ∃ v ∈ V \ U, Sum.inr v ∈ e := by
  obtain ⟨i, hi, E, hE, rfl⟩ := mem_colored.mp he
  obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hE
  by_contra! hno
  apply hu
  refine mem_colored.mpr ⟨i, hi, E, mem_powersetCard.mpr ⟨?_, hsize⟩, rfl⟩
  intro v hv
  by_contra h
  exact hno v (mem_sdiff.mpr ⟨hsub hv, h⟩) (vertex_mem.mpr hv)

section Degree

variable {H G : Finset (Finset α)} {x : α}

theorem degree_mono (h : G ⊆ H) : degree G x ≤ degree H x :=
  card_le_card (filter_subset_filter _ h)

theorem degree_split (G H : Finset (Finset α)) (x : α) :
    degree (G ∩ H) x + degree (G \ H) x = degree G x := by
  simp only [degree]
  have h₁ : (G ∩ H).filter (x ∈ ·) = (G.filter (x ∈ ·)).filter (· ∈ H) := by
    ext e
    simp [and_assoc, and_comm]
  have h₂ : (G \ H).filter (x ∈ ·) = (G.filter (x ∈ ·)).filter (· ∉ H) := by
    ext e
    simp [and_assoc, and_comm]
  rw [h₁, h₂, card_filter_add_card_filter_not]

theorem degree_full_split (h : G ⊆ H) (x : α) :
    degree G x + degree (H \ G) x = degree H x := by
  simpa only [inter_eq_right.mpr h] using degree_split H G x

end Degree

end FixK
