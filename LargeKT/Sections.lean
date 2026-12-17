module

public import LargeKT.Fibers

/-! Endpoint types given by the actual set outside a central interval. The
prefix constraints will be grouped, but there is no need to move the roots. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {a M n k : ℕ} {R E : Edge} {F : Family}

def sectionClass (n k a M : ℕ) (R : Edge) :=
  (slice n k).filter fun E => E \ Ico a (a + M) = R

def observed (n k a M : ℕ) := (slice n k).image (fun E => E \ Ico a (a+M))

theorem observed_iff : R ∈ observed n k a M ↔ (sectionClass n k a M R).Nonempty := by
  simp [observed, sectionClass, Finset.Nonempty]

theorem section_disjoint (n k a M : ℕ) :
    Pairwise (fun R R' => Disjoint (sectionClass n k a M R) (sectionClass n k a M R')) := by
  intro R R' h
  exact disjoint_left.mpr fun _ he he' =>
    h ((mem_filter.mp he).2.symm.trans (mem_filter.mp he').2)

theorem section_decompose (he : E ∈ sectionClass n k a M R) :
    E ∩ Ico a (a+M) ∈ (Ico a (a+M)).powersetCard (k - #R) ∧
    (E ∩ Ico a (a+M)) ∪ R = E := by
  obtain ⟨hm, hR⟩ := mem_filter.mp he
  subst R
  have hk := (mem_slice.mp hm).2
  have h := card_inter_add_card_sdiff E (Ico a (a+M))
  exact ⟨mem_powersetCard.mpr ⟨inter_subset_right .., by omega⟩, by ext; simp⟩

theorem observed_data (hr : R ∈ observed n k a M) :
    R ⊆ range n ∧ #R ≤ k ∧ Disjoint R (Ico a (a+M)) ∧ k - #R ≤ M := by
  obtain ⟨E, he⟩ := observed_iff.mp hr
  have h0 := (section_decompose he).1
  obtain ⟨hm, hR⟩ := mem_filter.mp he
  subst R
  obtain ⟨hs, hc⟩ := mem_slice.mp hm
  refine ⟨(sdiff_subset ..).trans hs, (card_le_card (sdiff_subset ..)).trans_eq hc,
    disjoint_sdiff_self_left, ?_⟩
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp h0
  exact h2.ge.trans ((card_le_card h1).trans_eq (by simp))

theorem section_recompose (hn : a + M ≤ n) (hr : R ∈ observed n k a M)
    {D : Edge} (hd : D ∈ (Ico a (a+M)).powersetCard (k - #R)) :
    D ∪ R ∈ sectionClass n k a M R ∧ (D ∪ R) ∩ Ico a (a+M) = D := by
  obtain ⟨hrs, hrk, hdis, _⟩ := observed_data hr
  obtain ⟨hds, hdk⟩ := mem_powersetCard.mp hd
  have hle : Ico a (a + M) ⊆ range n :=
    fun _ h => mem_range.mpr ((mem_Ico.mp h).2.trans_le hn)
  refine ⟨mem_filter.mpr ⟨mem_slice.mpr ⟨union_subset (hds.trans hle) hrs, ?_⟩, ?_⟩, ?_⟩
  · rw [card_union_of_disjoint (hdis.symm.mono_left hds), hdk, Nat.sub_add_cancel hrk]
  · ext x
    simp only [Finset.mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hx => h.2 (hds hx)),
      fun h => ⟨.inr h, disjoint_left.mp hdis h⟩⟩
  · ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun h => h.1.resolve_right (disjoint_right.mp hdis h.2),
      fun h => ⟨.inl h, hds h⟩⟩

theorem section_size (hn : a + M ≤ n) (hr : R ∈ observed n k a M) :
    #(sectionClass n k a M R) = M.choose (k - #R) := by
  have h : #(sectionClass n k a M R) = #((Ico a (a+M)).powersetCard (k - #R)) := by
    refine card_bij' (fun E _ => E ∩ Ico a (a+M)) (fun D _ => D ∪ R)
      (fun _ h => (section_decompose h).1) (fun _ h => (section_recompose hn hr h).1)
      (fun _ h => (section_decompose h).2) (fun _ h => (section_recompose hn hr h).2)
  simpa using h

theorem section_fraction (hn : a + M ≤ n) (hr : R ∈ observed n k a M) (F : Family) :
    (#(sectionClass n k a M R ∩ F) : ℝ) =
      #(sectionClass n k a M R) * centralDensity F R a M (k - #R) := by
  have h : #(sectionClass n k a M R ∩ F) = #(centralFiber F R a M (k - #R)) := by
    refine card_bij' (fun E _ => E ∩ Ico a (a+M)) (fun D _ => D ∪ R) ?_ ?_
      (fun _ h => (section_decompose (mem_inter.mp h).1).2)
      (fun _ h => (section_recompose hn hr (mem_filter.mp h).1).2)
    · intro E he
      obtain ⟨he, hf⟩ := mem_inter.mp he
      exact mem_filter.mpr ⟨(section_decompose he).1, by rwa [(section_decompose he).2]⟩
    · intro D hd
      obtain ⟨hd, hf⟩ := mem_filter.mp hd
      exact mem_inter.mpr ⟨(section_recompose hn hr hd).1, hf⟩
  have hp : (0 : ℝ) < M.choose (k - #R) := Nat.cast_pos.mpr
    (Nat.choose_pos (observed_data hr).2.2.2)
  rw [h, section_size hn hr, centralDensity, mul_div_cancel₀ _ hp.ne']

theorem section_before (he : E ∈ sectionClass n k a M R) {x : ℕ} (hx : x ≤ a) :
    E ∩ range x = R ∩ range x := by
  obtain ⟨_, h⟩ := mem_filter.mp he
  rw [← h]
  ext i
  simp only [mem_inter, mem_range, Finset.mem_sdiff, mem_Ico]
  grind

theorem section_after (he : E ∈ sectionClass n k a M R) {x : ℕ} (hx : a+M ≤ x) :
    #(E ∩ range x) = k - #R + #(R ∩ range x) := by
  obtain ⟨hd, hh⟩ := section_decompose he
  have hdis : Disjoint R (Ico a (a+M)) :=
    (observed_data (observed_iff.mpr ⟨E, he⟩)).2.2.1
  have hle : E ∩ Ico a (a+M) ⊆ range x :=
    fun _ h => mem_range.mpr ((mem_Ico.mp (mem_inter.mp h).2).2.trans_le hx)
  conv_lhs => rw [← hh]
  rw [union_inter_distrib_right, inter_eq_left.mpr hle, card_union_of_disjoint
    (hdis.symm.mono (inter_subset_right ..) (inter_subset_left ..)), (mem_powersetCard.mp hd).2]

theorem root_gap (hr : R ∈ observed n k a M) : R ∩ range (a+M) = R ∩ range a := by
  have hd := (observed_data hr).2.2.1
  ext x
  simp only [mem_inter, mem_range]
  constructor
  · intro h
    exact ⟨h.1, lt_of_not_ge (fun he => disjoint_left.mp hd h.1 (mem_Ico.mpr ⟨he, h.2⟩))⟩
  · exact fun h => ⟨h.1, by omega⟩

theorem sum_prefix_average (hk : 1 ≤ k) (hn : k ≤ n) (W : Edge) :
    av (slice n k) (fun E => (#(E ∩ W) : ℝ)) =
      (k : ℝ) / n * #(range n ∩ W) := by
  have h := linear_form_mean hk (by simpa : k ≤ #(range n))
    (fun i => if i ∈ W then 1 else 0)
  simpa only [slice, sum_boole, filter_mem_eq_inter, card_range] using h

end

end LargeKT
