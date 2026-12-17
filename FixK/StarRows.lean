module

public import FixK.StarFinish
public import FixK.Clique

/-! Translating shifted families into the degree inequalities of the star argument. -/

@[expose] public section

open Finset LargeKT SharpTailMatching.Matching

namespace FixK.Star

variable {t n k : ℕ} {F : Fin t → Family} {H : Edge}

def heads (t : ℕ) := range (t-1)
def outer (n t : ℕ) := range n \ heads t

def vertices (t : ℕ) (U : Edge) := U.image (Sum.inr : ℕ → Fin t ⊕ ℕ)

def colors (t : ℕ) := (univ : Finset (Fin t)).image (Sum.inl : Fin t → Fin t ⊕ ℕ)

def holes (n k t : ℕ) (A : Family) :=
  (slice n k \ (outer n t).powersetCard k) \ A

theorem ground_union (ht : t-1 ≤ n) :
    vertices t (heads t) ∪ vertices t (outer n t) = vertices t (range n) := by
  unfold vertices outer
  rw [← image_union, union_sdiff_of_subset (show heads t ⊆ range n from range_mono ht)]

theorem avoid_eq (hf : ∀ i, F i ⊆ slice n k) (H : Edge) :
    avoid (colored univ F) (vertices t H) = colored univ (fun i => tail n k H (F i)) := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hd⟩ := mem_filter.mp he
    obtain ⟨i, hi, E, hE, rfl⟩ := mem_colored.mp he
    obtain ⟨hs, hc⟩ := mem_slice.mp (hf i hE)
    refine mem_colored.mpr ⟨i,hi,E,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩, hE⟩,rfl⟩
    exact fun v hv => mem_sdiff.mpr ⟨hs hv, fun h =>
      disjoint_left.mp hd (vertex_mem.mpr hv) (mem_image_of_mem _ h)⟩
  · intro he
    obtain ⟨i, hi, E, hE, rfl⟩ := mem_colored.mp he
    obtain ⟨hsub, hf⟩ := mem_inter.mp hE
    refine mem_filter.mpr ⟨mem_colored.mpr ⟨i, hi,E,hf,rfl⟩, disjoint_left.mpr ?_⟩
    intro x hx he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    exact (mem_sdiff.mp ((mem_powersetCard.mp hsub).1 (vertex_mem.mp hx))).2 hv

theorem link_lower (x : ℕ) (hx : x ∈ H) (F : Fin t → Family) (n k : ℕ) :
    ∑ i, #(pureLink (range n \ H) k (F i) x) ≤
      #(links (colored univ F) (vertices t H) (.inr x)) := by
  let U := range n \ H
  let A := fun i => pureLink U k (F i) x
  have hnot (i) (E) (he : E ∈ A i) : x ∉ E :=
    fun hv => (mem_sdiff.mp ((mem_powersetCard.mp (mem_filter.mp he).1).1 hv)).2 hx
  rw [← card_colored (univ : Finset (Fin t)) A]
  apply card_le_card_of_injOn (fun e => insert (.inr x) e)
  · intro e he
    obtain ⟨i,hi,E,hE,rfl⟩ := mem_colored.mp he
    have heq : insert (.inr x) (attachColor i E) = attachColor i (insert x E) := by
      rw [attachColor, attachColor, image_insert, insert_comm]
    simp only [mem_coe, heq]
    refine mem_filter.mpr ⟨mem_colored.mpr ⟨i,hi,_,(mem_filter.mp hE).2,rfl⟩,
      Subset.antisymm ?_ (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨vertex_mem.mpr (mem_insert_self ..), mem_image_of_mem _ hx⟩))⟩
    intro y hy
    obtain ⟨hy, hv⟩ := mem_inter.mp hy
    obtain ⟨v,hvh,rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp (vertex_mem.mp hy) with rfl | hh
    · exact mem_singleton_self _
    · exact ((mem_sdiff.mp ((mem_powersetCard.mp (mem_filter.mp hE).1).1 hh)).2 hvh).elim
  · have ho (e) (he : e ∈ colored univ A) : Sum.inr x ∉ e := by
      obtain ⟨i,_,E,hE,rfl⟩ := mem_colored.mp he
      exact fun hv => hnot i E hE (vertex_mem.mp hv)
    intro e he f hf h
    simpa only [erase_insert (ho e he), erase_insert (ho f hf)] using
      congrArg (fun E => E.erase (.inr x)) h

theorem rich (hk : 1 ≤ k) (ht : t-1 ≤ n) (F : Fin t → Family)
    (x : ℕ) (hx : x ∈ heads t) :
    t*(n-(t-1)).choose (k-1) ≤ #(links (colored univ F) (vertices t (heads t)) (.inr x)) +
      degree (colored univ (fun i => holes n k t (F i))) (.inr x) := by
  rw [vertex_degree]
  apply le_trans _ (Nat.add_le_add_right (link_lower x hx F n k) _)
  rw [← sum_add_distrib]
  have heq : #(outer n t) = n-(t-1) := by
    rw [outer, heads, tail_ground_card (range_mono ht), card_range]
  rw [← heq, ← card_powersetCard]
  conv_lhs => lhs; rw [← card_fin t]
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i _
  let V := outer n t
  have hno (E) (he : E ∈ missingLink V k (F i) x) : x ∉ E :=
    fun hv => (mem_sdiff.mp ((mem_powersetCard.mp (mem_filter.mp he).1).1 hv)).2 hx
  have hmiss : #(missingLink V k (F i) x) ≤ degree (holes n k t (F i)) x := by
    unfold degree
    apply card_le_card_of_injOn (insert x)
    · intro E he
      obtain ⟨hE, hm⟩ := mem_filter.mp he
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hE
      have hn : x ∉ E := fun h => (mem_sdiff.mp (hs h)).2 hx
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_slice.mpr ⟨insert_subset
        ((range_mono ht) hx) (hs.trans sdiff_subset), ?_⟩, ?_⟩, hm⟩, mem_insert_self ..⟩
      · rw [card_insert_of_notMem hn,hc,Nat.sub_add_cancel hk]
      · exact fun h => (mem_sdiff.mp ((mem_powersetCard.mp h).1 (mem_insert_self ..))).2 hx
    · intro E he A ha h
      simpa only [erase_insert (hno E he), erase_insert (hno A ha)] using
        congrArg (fun E => E.erase x) h
  apply le_trans _ (Nat.add_le_add_left hmiss _)
  exact (card_filter_add_card_filter_not (s := V.powersetCard (k-1))
    (fun E => insert x E ∈ F i)).symm.le

theorem order (hf : ∀ i, F i ⊆ slice n k) (hs : ∀ i, Shifted (F i))
    (x : ℕ) (hx : x ∈ heads t) (v : ℕ) (hv : v ∈ outer n t) :
    degree (avoid (colored univ F) (vertices t (heads t))) (.inr v) ≤
      #(links (colored univ F) (vertices t (heads t)) (.inr x)) := by
  rw [avoid_eq hf, vertex_degree]
  apply le_trans _ (link_lower x hx F n k)
  apply sum_le_sum
  intro i _
  have hlt := (mem_range.mp hx).trans_le (le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hv).2))
  unfold degree
  apply card_le_card_of_injOn (fun E => E.erase v)
  · intro E he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨hE, hm⟩ := mem_inter.mp he
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hE
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset ..).trans hsub, (card_erase_of_mem hv).trans (by rw [hcard])⟩,
      hs i hm hlt (fun h => (mem_sdiff.mp (hsub h)).2 hx) hv⟩
  · intro E he A ha h
    simpa only [insert_erase (mem_filter.mp he).2, insert_erase (mem_filter.mp ha).2] using
      congrArg (insert v) h

theorem hole_count (ht : t-1 ≤ n) {A : Family} (hu : A ⊆ slice n k)
    (hx : LargeKT.star n k t < #A) :
    #(holes n k t A) ≤ #(tail n k (heads t) A) := by
  let W := (outer n t).powersetCard k
  have hw : W ⊆ slice n k := powersetCard_mono (sdiff_subset ..)
  have hsize : #(slice n k \ W) = LargeKT.star n k t := by
    rw [card_sdiff_of_subset hw, card_slice, LargeKT.star]
    unfold W outer heads
    rw [card_powersetCard, tail_ground_card (range_mono ht), card_range]
  have h1 := card_sdiff_add_card_inter (slice n k \ W) A
  have h2 := card_sdiff_add_card_inter A W
  have heq : (slice n k \ W) ∩ A = A \ W := by
    ext E
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu h.1,h.2⟩,h.1⟩⟩
  rw [heq,hsize] at h1
  rw [inter_comm] at h2
  change #((slice n k \ W) \ A) ≤ #(W ∩ A)
  omega

theorem supply (ht : t-1 ≤ n) (hk : 1 ≤ k)
    (hf : ∀ i, F i ⊆ slice n k) (hx : ∀ i, LargeKT.star n k t < #(F i))
    (Q : Finset (Fin t ⊕ ℕ)) (hQ : Q ⊆ vertices t (heads t)) (i : Fin t) :
    (#(vertices t (heads t)) - #Q)*(n-(t-1)).choose (k-1) <
      degree (avoid (colored univ F) Q) (.inl i) := by
  let U := (heads t).filter fun v => Sum.inr v ∈ Q
  have he : vertices t U = Q := by
    ext y
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hv).2
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (hQ h)
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩,rfl⟩
  rw [← he, avoid_eq hf, color_degree (mem_univ _), vertices, vertices,
    card_image_of_injective _ Sum.inr_injective, card_image_of_injective _ Sum.inr_injective,
    heads, card_range]
  have hu : U ⊆ range n := (filter_subset ..).trans (range_mono ht)
  have huc : #U ≤ t-1 := (card_le_card (show U ⊆ range (t-1) from filter_subset ..)).trans_eq
    (card_range _)
  have hl := choose_difference_lower (n-(t-1)) (t-1-#U) (k-1)
  rw [Nat.sub_add_cancel hk, show n-(t-1)+(t-1-#U) = n-#U by omega] at hl
  let W := (range n \ U).powersetCard k
  have hw : W ⊆ slice n k := powersetCard_mono (sdiff_subset ..)
  have hsize : #W = (n-#U).choose k := by rw [show W = _ from rfl,card_powersetCard,tail_ground_card hu]
  have hsmall := card_le_card (sdiff_subset_sdiff (hf i) (Subset.refl W))
  rw [card_sdiff_of_subset hw, card_slice,hsize] at hsmall
  have hid := card_sdiff_add_card_inter (F i) W
  rw [inter_comm] at hid
  have hle := Nat.choose_le_choose k (Nat.sub_le n #U)
  specialize hx i
  unfold LargeKT.star at hx
  change _ < #(W ∩ F i)
  have hge := Nat.choose_le_choose k (show n-(t-1) ≤ n-#U by omega)
  omega

theorem full (ht : t-1 ≤ n) (F : Fin t → Family) :
    ∀ e ⊆ colors t ∪ (vertices t (heads t) ∪ vertices t (outer n t)),
      #e = k+1 → #(e ∩ colors t) = 1 → ¬Disjoint e (vertices t (heads t)) →
      e ∈ colored univ F ∨ e ∈ colored univ (fun i => holes n k t (F i)) := by
  rw [ground_union ht]
  intro e he hc hx hd
  rcases colored_complete univ (range n) k F e he hc hx with h | h
  · exact .inl h
  obtain ⟨i, hi, E, hE, rfl⟩ := mem_colored.mp h
  obtain ⟨hE, hm⟩ := mem_sdiff.mp hE
  refine .inr (mem_colored.mpr ⟨i, hi, E, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hE, ?_⟩, hm⟩, rfl⟩)
  intro h
  obtain ⟨y,hy,hyh⟩ := not_disjoint_iff.mp hd
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hyh
  exact (mem_sdiff.mp ((mem_powersetCard.mp h).1 (vertex_mem.mp hy))).2 hv

end FixK.Star
