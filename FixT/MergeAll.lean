module

public import FixT.MergeStable
public import FixT.LightCoordinate

/-! The mixed-coordinate sum tends uniformly to zero on any fixed
positive slope threshold, in both branches of the extremal argument. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

variable {s t N i : ℕ} {V U : Edge} {P : Edge → Prop} {T : Table}

theorem Trigger.slope (ht : 3 ≤ t) (h : Trigger N U P) (hd : Disjoint V U)
    (hi : i ∈ U) (T : Table) (c : ℝ) :
    Cube.slope (p t) (V ∪ U) ((T.gate V U P).tilt c) i ≤ p t^N := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hi' := disjoint_right.mp hd hi
  have he : (V ∪ U).erase i = V ∪ U.erase i := by ext; simp; grind
  let f (A : Edge) := flag (P (insert i A) ∧ ¬P A)
  have he₁ : bern (p t) (V ∪ U.erase i)
      (diff i ((T.gate V U P).tilt c)) ≤ bern (p t) (U.erase i) f := by
    rw [← bern_marginal (show U.erase i ⊆ V ∪ U.erase i from subset_union_right)]
    apply bern_le hp.le (by linarith)
    intro A ha
    have hm : i ∉ A := fun he => (mem_union.mp (ha he)).elim hi' (notMem_erase i U)
    have hh : A ∩ U.erase i = A ∩ U := by ext; simp;grind
    have hs : P (A ∩ U) → P (insert i (A ∩ U)) := h.1 _ (inter_subset_right ..) i hi
    rw [hh]
    unfold diff Table.tilt
    simp only [Table.gate,Table.zero,insert_inter_of_mem hi,insert_inter_of_notMem hi',
      sub_sub_sub_cancel_right]
    by_cases hA : P (A ∩ U)
    · by_cases hk : T.K (A ∩ V) <;> simp [hA,hs hA,flag,f,hk]
    by_cases hb : P (insert i (A ∩ U)) <;> by_cases hk : T.K (A ∩ V) <;>
      simp [hA,hb,hk,flag,f]
  unfold Cube.slope
  rw [he]
  exact (mul_le_mul_of_nonneg_left he₁ (by linarith : 0 ≤ 1-p t)).trans
    ((mul_le_of_le_one_left (prob_bounds ht (U.erase i) _).1 (by linarith)).trans (h.small ht hi))

def Chain.Merged {s : ℕ} (b : Chain s) :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n in along, ∀ i ∈ b.V n,
    δ ≤ b.rawSlope n i → b.pairRow n i ≤ ε

theorem Extremal.row_control (hs : 3 ≤ s) (hu : Upper s) (e : Extremal (s+1))
    (n : ℕ) (i : ℕ) (hi : i ∈ e.V n) (hpos : p (s+1)^n < (e.T n).w s (e.V n) i) :
    ∑ j ∈ (e.V n).erase i with (e.T n).w s (e.V n) j < 0,
      (max 0 (coeff (p (s+1)) (e.V n) ((e.T n).tilt (odds (s+1))) {i,j}))^2 ≤
      pairLoss (s+1) (e.ground n) (e.aux n) (e.original n) (e.event n) := by
  classical
  let I := ((e.V n).erase i).filter (fun j => (e.T n).w s (e.V n) j < 0)
  have ht : 3 ≤ s+1 := by omega
  have h₀ : 0 < (e.T n).w s (e.V n) i := (pow_pos (probs ht).1 _).trans hpos
  have horig : i ∈ e.ground n := (mem_union.mp hi).resolve_right (fun h =>
    hpos.not_ge ((e.trigger n).slope ht (e.disjoint n) h (e.original n) (odds s)))
  have hup : (e.original n).Up (e.ground n) i := by
    rcases (e.opt n).unate i horig with h|h
    · exact h
    have hd : (e.T n).Down (e.V n) i := (gate_original (e.disjoint n) horig).2 h
    rw [hd.w_eq hs] at h₀
    exact (h₀.not_ge (neg_nonpos.mpr ((e.T n).downSize_bounds hs (e.V n) i).1)).elim
  have hin : I.image (fun j => ({i,j}:Edge)) ⊆
      (e.ground n).powerset.filter (MarkedPair (e.ground n) (e.original n)) := by
    apply image_subset_iff.mpr
    intro j hj
    obtain ⟨hj',hw⟩ := mem_filter.mp hj
    obtain ⟨hne,hv⟩ := mem_erase.mp hj'
    have hO : j ∈ e.ground n := (mem_union.mp hv).resolve_right fun h => hw.not_ge
      ((gate_fresh (e.disjoint n) h (e.trigger n).1).signed hs hu (e.standard n) hv).1
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset horig (singleton_subset_iff.mpr hO)),
      i,horig,j,hO,hne.symm,hup,rfl⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun S => (max 0 (coeff (p (s+1))
    (e.V n) ((e.T n).tilt (odds (s+1))) S))^2) hin (fun _ _ _ => sq_nonneg _)
  rw [sum_image (pair_injective (by simp [I] : i ∉ I))] at hh
  exact hh

theorem Chain.Selected.merged {b : Chain s} (hb : b.Selected) (hs : 3 ≤ s) (hu : Upper s) :
    b.Merged := by
  intro δ ε hδ hε
  rcases hb with ⟨h,_,e,hV,hT⟩ | ⟨h,_⟩
  · have ht : 3 ≤ s+1 := by omega
    obtain ⟨hp,hq,hpq⟩ := probs ht
    have ha := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le
      (by linarith : p (s+1) < 1)).mono_left (Ultrafilter.of_le atTop)
    filter_upwards [ha.eventually_lt_const hδ,(e.pairLoss_zero ht h).eventually_lt_const hε]
      with n hn hh i hi hi'
    unfold pairRow rawSlope at *
    rw [hV,hT] at hi' ⊢
    rw [hV] at hi
    exact (e.row_control hs hu n i hi (hn.trans_le hi')).trans hh.le
  exact b.merge_of_upper hs hu h hδ ε hε

theorem Chain.Selected.merge_small {b : Chain s} (hb : b.Selected) (hs : 3 ≤ s) (hu : Upper s) :
    b.MergeSmall := fun ε hε => hb.merged hs hu _ ε (by norm_num : (0:ℝ) < 1/2) hε

end
end FixT
