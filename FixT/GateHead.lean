module

public import FixT.Pivot

/-! Complete an undersized head by auxiliary coordinates. Any tail slope
bounded away from zero must eventually belong to the original ground. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {V U H A : Edge} {P Q : Edge → Prop} {i j s : ℕ} {T : Table}

theorem gate_priority (hd : Disjoint V U) (hi : i ∈ V) (hj : j ∈ V)
    (hp : Priority V P i j) (Q : Edge → Prop) :
    Priority (V ∪ U) (fun X => P (X ∩ V) ∧ Q (X ∩ U)) i j := by
  intro A _ h₁ h₂
  simp only [insert_inter_of_mem hi,insert_inter_of_mem hj,
    insert_inter_of_notMem (disjoint_left.mp hd hi),insert_inter_of_notMem (disjoint_left.mp hd hj)]
  exact fun h => ⟨hp _ (inter_subset_right ..) (notMem_mono (inter_subset_left ..) h₁)
    (notMem_mono (inter_subset_left ..) h₂) h.1,h.2⟩

theorem aux_many (hs : 3 ≤ s) (h : ¬ Upper (s+1)) (e : Extremal (s+1)) :
    ∀ᶠ n in along, s ≤ #(e.aux n) := by
  have ht : 3 ≤ s+1 := by omega
  have hx := best_gt ht h
  have hp := odds_pos ht
  have hl := hp.trans hx
  have ht₀ := div_pos hp hl
  have ht₁ := (div_lt_one hl).mpr hx
  filter_upwards [e.adjusted.eventually_const_lt ht₀,e.adjusted.eventually_lt_const ht₁,
    (eventually_ge_atTop s).filter_mono (Ultrafilter.of_le atTop)] with n h₁ h₂ hn
  by_cases he : (e.aux n).Nonempty
  · obtain ⟨i,hi⟩ := he
    obtain ⟨W,hw,hc,_⟩ := (e.trigger n).2 i hi
    exact hn.trans (hc.ge.trans (card_le_card (hw.trans (erase_subset ..))))
  have he' := not_nonempty_iff_eq_empty.mp he
  by_cases hh : e.event n ∅
  · simp [prob,bern,LargeKT.Bridge.weight,flag,he',hh] at h₂
  · simp [prob,bern,LargeKT.Bridge.weight,flag,he',hh] at h₁

theorem augment_head (hd : Disjoint V U) (hv : H ⊆ V) (hh : #H ≤ s) (hu : s ≤ #U) :
    ∃ L : Edge, L ⊆ V ∪ U ∧ H ⊆ L ∧ #L = s ∧ ∀ j ∈ L, j ∈ H ∨ j ∈ U := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq ((Nat.sub_le s #H).trans hu)
  exact ⟨H ∪ A,union_subset_union hv ha,subset_union_left,
    by rw [card_union_of_disjoint (hd.mono hv ha),hc];omega,
    fun _ h => (mem_union.mp h).imp_right fun hj => ha hj⟩

theorem gated_heads {b : Chain s} (hs : 3 ≤ s) (h : ¬Upper (s+1))
    (e : Extremal (s+1)) {J : ℕ → Edge}
    (htop : ∀ n, TopPoints s (e.ground n) (J n) (e.original n))
    (hV : b.V = e.V) (hT : b.T = e.T) (ha : 0 < b.a) : Nonempty b.Heads := by
  classical
  have ht : 3 ≤ s+1 := by omega
  let L := fun n (hh : s ≤ #(e.aux n)) =>
    augment_head (e.disjoint n) (htop n).sub (htop n).size hh
  let H := fun n => if hh : s ≤ #(e.aux n) then (L n hh).choose else ∅
  have hsel : ∀ᶠ n in along, H n ⊆ b.V n ∧ J n ⊆ H n ∧ #(H n) = s ∧
      ∀ j ∈ H n, j ∈ J n ∨ j ∈ e.aux n := by
    filter_upwards [aux_many hs h e] with n hn
    rw [hV,show H n = (L n hn).choose from dite_eq_left hn]
    exact (L n hn).choose_spec
  have hinit : b.Initial H := by
    refine ⟨hsel.mono (fun _ hn => hn.1),hsel.mono (fun _ hn => hn.2.2.1),?_⟩
    filter_upwards [hsel] with n hn j hj
    rw [hT,hV]
    rcases hn.2.2.2 j hj with hj'|hj'
    · exact gate_up (e.disjoint n) ((htop n).sub hj') ((htop n).inc j hj')
    exact gate_fresh (e.disjoint n) hj' (e.trigger n).1
  obtain ⟨α,hα,ha'⟩ := hinit.limit hs ha
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le
    (by linarith : p (s+1) < 1)).mono_left (Ultrafilter.of_le atTop)
  have her := hlim.add (e.slack_zero ht h)
  rw [zero_add] at her
  apply Chain.choose_heads hs hinit hα ha' her
  filter_upwards [hsel] with n hn i hi hbig
  obtain ⟨hi,hiH⟩ := mem_sdiff.mp hi
  have hiJ : i ∉ J n := fun hx => hiH (hn.2.1 hx)
  have hsl : 0 ≤ e.slack n := mul_nonneg (by linarith [(phase_bounds ht).2]) (abs_nonneg _)
  have hpos : p (s+1)^n < b.fullSlope n i :=
    (le_add_of_nonneg_right hsl).trans_lt hbig
  rw [hV] at hi
  unfold Chain.fullSlope at hpos
  rw [hV,hT] at hpos
  have hgi : i ∈ e.ground n := (mem_union.mp hi).resolve_right fun he =>
    hpos.not_ge ((e.trigger n).slope ht (e.disjoint n) he (e.original n) (odds (s+1)))
  have hx : #(J n) = s ∧ Head (e.ground n) (J n) (e.original n).B ∧
      Head (e.ground n) (J n) (e.original n).K := by
    rcases (htop n).dichotomy with hh|hd
    · exact hh
    have hd' : (e.T n).Down (e.V n) i := (gate_original (e.disjoint n) hgi).2 (hd i hgi hiJ)
    have h₀ : Cube.slope (p (s+1)) (e.V n) ((e.T n).tilt (odds (s+1))) i ≤ 0 := by
      rw [hd'.weight ht]
      obtain ⟨hb,he⟩ := (e.T n).section_probs hs (e.V n) i
      exact neg_nonpos.mpr (add_nonneg hb.1 (mul_nonneg (odds_pos ht).le he.1))
    exact (hpos.not_ge (h₀.trans (pow_nonneg hp.le _))).elim
  have hHJ := eq_of_subset_of_card_le hn.2.1 (hn.2.2.1.le.trans hx.1.ge)
  unfold Chain.fullSlope
  rw [hV,hT,← hHJ]
  constructor
  · intro j hj
    have hgj := (htop n).sub hj
    have hji := ne_of_mem_of_not_mem hj hiJ
    apply singleton_compare hs (mem_union_left (e.aux n) hgj) hi hji
    · intro A _ hh₁ hh₂
      simp only [Extremal.T, Table.gate,insert_inter_of_mem hgj,insert_inter_of_mem hgi]
      exact hx.2.1 j hj i hgi hiJ _ (inter_subset_right ..)
        (notMem_mono (inter_subset_left ..) hh₁) (notMem_mono (inter_subset_left ..) hh₂)
    exact gate_priority (e.disjoint n) hgj hgi (hx.2.2 j hj i hgi hiJ) (e.event n)
  have hpin := pin_legal (e.opt n).legal (htop n).sub hx.1 hx.2.1 hx.2.2 hgi hiJ
  have hn' := Table.pin_nested hgi (e.opt n).nested (J n)
  have hd' : Disjoint (pinned (e.ground n) (J n) i) (e.aux n) :=
    (e.disjoint n).mono_left ((sdiff_subset ..).trans (erase_subset ..))
  unfold Extremal.T Extremal.V
  rw [gate_pin_value (e.disjoint n) hgi (htop n).sub]
  exact (e.compare ht h n hd' hpin hn').trans
    (add_le_add le_rfl (le_add_of_nonneg_left (pow_nonneg hp.le _)))

end
end FixT
