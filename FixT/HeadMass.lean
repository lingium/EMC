module

public import FixT.Head

/-! Head budget from empty and singleton sections. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

variable {V H : Edge} {s : ℕ} {T : Table}

theorem p_relation (hs : 3 ≤ s) : p s * q (s+1) = p (s+1) := by
  have hp := (probs (show 3 ≤ s+1 by omega)).2.2
  rw [show q (s+1) = 1 - p (s+1) by linarith]
  exact (conditional_bias hs).2.2.1

theorem singleton_weight (hs : 3 ≤ s) (hH : #H = s) (i : ℕ) :
    LargeKT.Bridge.weight (p (s+1)) H {i} = baseMass s * p s := by
  have hq := (probs (show 3 ≤ s+1 by omega)).2.2
  rw [LargeKT.Bridge.weight,card_singleton,hH,pow_one,show 1-p (s+1) = q (s+1) by linarith,
    baseMass,show q (s+1)^s = q (s+1)*q (s+1)^(s-1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
  linarith only [congrArg (· * q (s+1)^(s-1)) (p_relation hs)]

theorem small_sections (hs : 3 ≤ s) (hH : #H = s) {f : Edge → ℝ} (hf : ∀ A, 0 ≤ f A) :
    baseMass s * (f ∅ + p s * ∑ i ∈ H, f {i}) ≤ bern (p (s+1)) H f := by
  classical
  let I := H.image (fun i => ({i} : Edge))
  have hI : insert ∅ I ⊆ H.powerset := insert_subset (mem_powerset.mpr (empty_subset _))
    (image_subset_iff.mpr fun _ hi => mem_powerset.mpr (singleton_subset_iff.mpr hi))
  have he : ∅ ∉ I := by simp [I]
  obtain ⟨hp,hq,hpq⟩ := probs (show 3 ≤ s+1 by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hI (f := fun A =>
    LargeKT.Bridge.weight (p (s+1)) H A * f A)
    (fun A _ _ => mul_nonneg (weight_nonneg hp.le (by linarith) ..) (hf A)))
  have hz : LargeKT.Bridge.weight (p (s+1)) H ∅ = baseMass s := by
    simp [LargeKT.Bridge.weight,hH,baseMass,show 1-p (s+1) = q (s+1) by linarith]
  rw [sum_insert he,hz]
  unfold I
  rw [sum_image (by intro i _ j _ h; simpa using h)]
  simp_rw [singleton_weight hs hH]
  rw [← mul_sum,mul_add,mul_assoc]

theorem Table.head_budget (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (T : Table) :
    T.value (s+1) V ≤ x (s+1) +
      baseMass s*(bern (p (s+1)) (V \ H) (T.F (s+1)) -
        bern (p (s+1)) (V \ H) (T.headMiss s H)) := by
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hsplit := split_bern (show Disjoint (V \ H) H from disjoint_sdiff_self_left)
    (p (s+1)) (T.F (s+1))
  rw [sdiff_union_of_subset hH, T.F_mean ht] at hsplit
  rw [hsplit,← bern_sub,← bern_mul,← bern_const (p (s+1)) (V \ H) (x (s+1)),← bern_add]
  refine bern_le hp.le (by linarith) fun A _ => ?_
  have h := small_sections hs hh (f := fun X => 1 - T.F (s+1) (A ∪ X))
    (fun _ => sub_nonneg.mpr (T.F_bounds ht _).2)
  rw [bern_sub,bern_one] at h
  simp only [union_empty,union_singleton] at h
  rw [headMiss,show x (s+1) = 1-baseMass s by simp [x,baseMass]]
  linarith only [h]

end
end FixT
