module

public import FixK.DenseBlock
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Dense rainbow completion at fixed rank

The estimates are stated for the augmented hypergraph, where every edge
uses one color vertex. The parameter `m` bounds the number of exceptional
colors and vertices together. The parameter `B` bounds the missing degree
of every nonexceptional vertex.
-/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK

variable {α : Type*} [DecidableEq α] {C V X : Finset α}
  {H D M : Finset (Finset α)} {k r s B L m : ℕ}

/-- Cover a small prescribed set of exceptional vertices by a matching. -/
theorem cover_exceptional (hV : IsOn V H) (hu : IsUniform r H)
    (hc : CodegreesAtMost V H L) (hX : X ⊆ V)
    (hdeg : ∀ x ∈ X, r * #X * L < degree H x) :
    ∃ M ⊆ H, IsMatching M ∧ #M ≤ #X ∧ X ⊆ M.biUnion id := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simp [IsMatching, Set.Pairwise], by simp, empty_subset _⟩
  | @insert x X hx ih =>
    have hle := card_le_card (subset_insert x X)
    obtain ⟨M, hm, hpair, hcard, hcov⟩ := ih ((subset_insert ..).trans hX)
      (fun v hv => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)).trans_lt
        (hdeg v (mem_insert_of_mem hv)))
    by_cases hxM : x ∈ M.biUnion id
    · exact ⟨M, hm, hpair, hcard.trans hle, insert_subset hxM hcov⟩
    have hsub : M.biUnion id ⊆ V := biUnion_subset.mpr fun e he => hV e (hm he)
    have hbig : #(M.biUnion id) * L < degree H x := by
      rw [hpair.card_biUnion (hu.mono hm)]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hcard.trans hle))).trans_lt
        (hdeg x (mem_insert_self ..))
    obtain ⟨e, he, hxe, hd⟩ := link_avoids hc (hX (mem_insert_self ..)) hsub hxM hbig
    refine ⟨insert e M, insert_subset he hm, hpair.insert
      (fun f hf => hd.mono_right (subset_biUnion_of_mem id hf)), ?_, ?_⟩
    · rw [card_insert_of_notMem hx]
      exact (card_insert_le ..).trans (Nat.succ_le_succ hcard)
    · rw [biUnion_insert]
      exact insert_subset (mem_union_left _ hxe) (hcov.trans (subset_union_right ..))

theorem CompleteOutside.restrict (h : CompleteOutside C V k H D) (hCV : Disjoint C V)
    {C' V' : Finset α} (hc : C' ⊆ C) (hv : V' ⊆ V) :
    CompleteOutside C' V' k (H.filter fun e => e ⊆ C' ∪ V') D := by
  intro e he hr hcard
  have heq : e ∩ C = e ∩ C' := by
    apply Subset.antisymm _ (inter_subset_inter_left hc)
    intro x hx
    obtain ⟨hx, hxc⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hx, (mem_union.mp (he hx)).resolve_right
      (fun h' => disjoint_left.mp hCV hxc (hv h'))⟩
  rw [← heq] at hcard
  exact (h e (he.trans (union_subset_union hc hv)) hr hcard).imp_left
    fun h' => mem_filter.mpr ⟨h', he⟩

/-- One color per edge gives the exact number of colors left. Each
matching edge removes at most `k` ordinary vertices. -/
theorem remaining_sizes (hCV : Disjoint C V) (hC : #C = s) (hV : k*s ≤ #V)
    (hm : IsMatching M) (hu : IsUniform (k+1) M) (hc : ∀ e ∈ M, #(e ∩ C) = 1) :
    #M ≤ s ∧ #(C \ M.biUnion id) = s - #M ∧ k*(s-#M) ≤ #(V \ M.biUnion id) := by
  have hcount (W : Finset α) : #(M.biUnion id ∩ W) = ∑ e ∈ M, #(e ∩ W) := by
    rw [biUnion_inter, card_biUnion]
    · rfl
    intro a he b hf hne
    exact (hm he hf hne).mono (inter_subset_left ..) (inter_subset_left ..)
  have hcolors : #(M.biUnion id ∩ C) = #M := by
    rw [hcount, sum_congr rfl hc]
    simp
  have hvertices : #(M.biUnion id ∩ V) ≤ k*#M := by
    rw [hcount]
    have hb (e) (he : e ∈ M) : #(e ∩ V) ≤ k := by
      have hd : Disjoint (e ∩ C) (e ∩ V) := hCV.mono
        (inter_subset_right ..) (inter_subset_right ..)
      have ht : #(e ∩ C ∪ e ∩ V) ≤ #e := card_le_card (union_subset inter_subset_left inter_subset_left)
      rw [card_union_of_disjoint hd, hc e he, hu e he] at ht
      omega
    exact (sum_le_sum hb).trans_eq (by simp [Nat.mul_comm])
  rw [card_sdiff, card_sdiff, hcolors, hC, Nat.mul_sub]
  exact ⟨hcolors ▸ (card_le_card (inter_subset_right ..)).trans_eq hC, rfl,
    by omega⟩

/-- Combine a matching with a matching on untouched vertices. -/
theorem join_matching {N : Finset (Finset α)}
    (hm : IsMatching M) (hn : IsMatching N)
    (hne : ∀ e ∈ M, e.Nonempty)
    (hdis : ∀ f ∈ N, Disjoint f (M.biUnion id)) :
    IsMatching (M ∪ N) ∧ #(M ∪ N) = #M + #N := by
  have hd (e) (he : e ∈ M) (f) (hf : f ∈ N) : Disjoint e f :=
    ((hdis f hf).mono_right (subset_biUnion_of_mem id he)).symm
  constructor
  · intro e he f hf hne
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact hm he hf hne
    · exact hd e he f hf
    · exact (hd f hf e he).symm
    · exact hn he hf hne
  · apply card_union_of_disjoint
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨x, hx⟩ := hne e he
    exact disjoint_left.mp (hd e he e hf) hx hx

/-- Exact completion after removing all exceptional colors and vertices.
Only exceptional vertices require lower degree bounds. -/
theorem dense_exceptional (hCV : Disjoint C V) (hC : #C = s) (hV : k*s ≤ #V)
    (hground : IsOn (C ∪ V) H) (hu : IsUniform (k+1) H)
    (hc : ∀ e ∈ H, #(e ∩ C) = 1)
    (hfull : CompleteOutside C V k H D) (hcodeg : CodegreesAtMost (C ∪ V) H L)
    (hX : X ⊆ C ∪ V) (hbad : #X ≤ m)
    (hdeg : ∀ x ∈ X, (k+1)*m*L < degree H x)
    (hgood : ∀ x ∈ C ∪ V, x ∉ X → degree D x ≤ B)
    (hsize : (k+1)*B < (s-m-1).descFactorial k) :
    ∃ P ⊆ H, IsMatching P ∧ #P = s := by
  obtain ⟨M, hM, hm, hcard, hcov⟩ := cover_exceptional hground hu hcodeg hX
    (fun x hx => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbad)).trans_lt (hdeg x hx))
  obtain ⟨hms, hmc, hmv⟩ := remaining_sizes hCV hC hV hm (hu.mono hM) (fun e he => hc e (hM he))
  obtain ⟨W, hW, hw⟩ := exists_subset_card_eq hmv
  have hvg : W ⊆ V := hW.trans sdiff_subset
  have hsub : C \ M.biUnion id ∪ W ⊆ C ∪ V :=
    union_subset_union (sdiff_subset ..) hvg
  have hav : Disjoint (C \ M.biUnion id ∪ W) (M.biUnion id) := by
    apply disjoint_left.mpr
    intro x hx hh
    rcases mem_union.mp hx with hx | hx
    · exact (mem_sdiff.mp hx).2 hh
    · exact (mem_sdiff.mp (hW hx)).2 hh
  have hsz : (k+1)*B < (s-#M-1).descFactorial k := by
    refine hsize.trans_le ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  have hde (x) (hx : x ∈ (C \ M.biUnion id) ∪ W) : degree D x ≤ B :=
    hgood x (hsub hx) fun h => disjoint_left.mp hav hx (hcov h)
  obtain ⟨N, hN, hn, hnc⟩ := dense_block (hCV.mono (sdiff_subset ..) hvg) hmc hw
    (hfull.restrict hCV (sdiff_subset ..) hvg) hde hsz
  have hne (e) (he : e ∈ M) : e.Nonempty := card_pos.mp (by rw [hu e (hM he)]; omega)
  obtain ⟨hpair, hcnt⟩ := join_matching hm hn hne
    (fun f hf => hav.mono_left (mem_filter.mp (hN hf)).2)
  exact ⟨M ∪ N, union_subset hM (hN.trans (filter_subset _ _)), hpair, by omega⟩

/-- The number of vertices of degree above a threshold is controlled by
the total number of missing incidences. -/
theorem high_degree_count (X : Finset α) (hu : IsUniform r D) (B : ℕ) :
    #{v ∈ X | B < degree D v} * (B+1) ≤ r * #D := by
  let Y := X.filter fun v => B < degree D v
  calc
    _ = ∑ _v ∈ Y, (B+1) := by simp [Y]
    _ ≤ ∑ v ∈ Y, degree D v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
    _ = ∑ e ∈ D, #(Y ∩ e) := by
      simp only [degree, card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← card_filter, filter_mem_eq_inter]
    _ ≤ ∑ _e ∈ D, r := sum_le_sum fun e he =>
      (card_le_card inter_subset_right).trans_eq (hu e he)
    _ = _ := by simp [Nat.mul_comm]

/-- Average defect controls the number of exceptions. -/
theorem dense_count (hCV : Disjoint C V) (hC : #C = s) (hV : k*s ≤ #V)
    (hground : IsOn (C ∪ V) H) (hu : IsUniform (k+1) H)
    (hc : ∀ e ∈ H, #(e ∩ C) = 1)
    (hfull : CompleteOutside C V k H D) (hdu : IsUniform (k+1) D)
    (hcodeg : CodegreesAtMost (C ∪ V) H L)
    (havg : (k+1)*#D < (m+1)*(B+1))
    (hdeg : ∀ x ∈ C ∪ V, (k+1)*m*L < degree H x)
    (hsize : (k+1)*B < (s-m-1).descFactorial k) :
    ∃ P ⊆ H, IsMatching P ∧ #P = s := by
  let X := (C ∪ V).filter fun v => B < degree D v
  have hx : #X ≤ m :=
    Nat.le_of_lt_succ (lt_of_mul_lt_mul_right
      ((high_degree_count (C ∪ V) hdu B).trans_lt havg) (Nat.zero_le _))
  exact dense_exceptional hCV hC hV hground hu hc hfull hcodeg (filter_subset _ _) hx
    (fun x hx => hdeg x (mem_filter.mp hx).1)
    (fun _ hv hn => le_of_not_gt fun h => hn (mem_filter.mpr ⟨hv, h⟩)) hsize

/-- A fixed constant depending only on rank and the reciprocal of the
minimum degree coefficient. -/
def denseConstant (k p : ℕ) : ℕ :=
  (k+1) * (4 * (p * (k+1) * (k+2)^(k-1))) * (2^(k+1) * (k+1))

/-- Quantitative dense rainbow completion for fixed rank. Degree is measured
in units of `s^k` on the augmented ground of colors and vertices. -/
theorem dense_completion {p : ℕ} (hk : 1 ≤ k) (hp : 0 < p) (hs : 4*(k+1) ≤ s)
    (hCV : Disjoint C V) (hC : #C = s) (hV : k*s ≤ #V) (hcap : #V ≤ (k+1)*s)
    (hground : IsOn (C ∪ V) H) (hu : IsUniform (k+1) H)
    (hc : ∀ e ∈ H, #(e ∩ C) = 1)
    (hfull : CompleteOutside C V k H D) (hdu : IsUniform (k+1) D)
    (havg : denseConstant k p * #D ≤ s^(k+1))
    (hdeg : ∀ x ∈ C ∪ V, s^k ≤ p * degree H x) :
    ∃ P ⊆ H, IsMatching P ∧ #P = s := by
  let A := p*(k+1)*(k+2)^(k-1)
  let R := 4*A
  let Q := 2^(k+1)*(k+1)
  let m := s/R
  let B := s^k/Q
  let L := ((k+2)*s)^(k-1)
  have hs0 : 0 < s := by omega
  have hA : 0 < A := by unfold A; positivity
  have hR : 0 < R := by unfold R; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hm : 4*(A*m) ≤ s := by rw [← mul_assoc]; exact Nat.mul_div_le s R
  have hm' : 4*m ≤ s := (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hA)).trans hm
  refine dense_count (B := B) (L := L) (m := m) hCV hC hV hground hu hc hfull hdu ?_ ?_ ?_ ?_
  · intro v hv w hw hne
    have hbound := codegree_le_choose hground hu hv hw hne
    rw [show k+1-2 = k-1 by omega] at hbound
    refine hbound.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _))
    rw [card_union_of_disjoint hCV, hC, show (k+2)*s = (k+1)*s + s by ring]
    omega
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (R*Q))
    calc
      _ = denseConstant k p * #D := by unfold denseConstant R A Q; ring
      _ ≤ s^(k+1) := havg
      _ = s * s^k := by ring
      _ < R*(m+1) * (Q*(B+1)) := Nat.mul_lt_mul_of_lt_of_le
        (Nat.lt_mul_div_succ s hR) (Nat.lt_mul_div_succ (s^k) hQ).le (by positivity)
      _ = _ := by ring
  · intro x hx
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    calc
      _ = A*m * s^(k-1) := by unfold L A; rw [mul_pow]; ring
      _ < s * s^(k-1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = s^k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      _ ≤ _ := hdeg x hx
  · have hrough : 2^k * ((k+1)*B) < s^k := by
      have hle : 2 * (2^k * ((k+1)*B)) ≤ s^k := by
        rw [← mul_assoc, ← pow_succ', ← mul_assoc]
        exact Nat.mul_div_le (s^k) Q
      have : 0 < s^k := by positivity
      omega
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^k))
    refine hrough.trans_le ?_
    calc
      s^k ≤ (2 * ((s-m-1)+1-k))^k := Nat.pow_le_pow_left (by omega) _
      _ = 2^k * ((s-m-1)+1-k)^k := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)

end FixK
