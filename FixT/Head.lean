module

public import FixT.Score
public import FixT.Intervals
public import FixT.Coloring

/-! Allocate the distinguished points to the remaining colour classes. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube

namespace FixT
noncomputable section
variable {t s : ℕ} {T : Table} {V H Y A : Edge}

theorem mass_lower (hs : 3 ≤ s) : 1 ≤ s * (1-x (s+1)) := by
  rcases hs.eq_or_lt with h | h
  · subst s; norm_num [x,q]
  have h₁ := (LogComparison.parameter_ranges h).2.2.1
  have hp := (probs hs).1
  have hu : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  have hb : 1/3 ≤ baseMass s := by
    unfold Bernstein.blo at h₁
    nlinarith [mul_le_mul_of_nonneg_left hu hp.le]
  rw [show 1-x (s+1) = baseMass s by simp [x,baseMass]]
  have h₃ : (3:ℝ) ≤ s := by exact_mod_cast hs
  nlinarith

namespace Table

theorem F_formula (ht : 3 ≤ t) (T : Table) (A : Edge) :
    T.F t A = x t*flag (T.B A) + (1-x t)*flag (T.K A) := by
  have hx : 0 < 1-x t := by linarith [(phase_bounds ht).2,(probs ht).2.2,(probs ht).1]
  by_cases hb : T.B A
  · simp [F,J,Table.zero,flag,hb]
  have hz : T.zero A := hb
  rw [F,J,flag_of _ hz,flag_not _ hb,mul_zero,zero_add,mul_one,odds,mul_sub,
    mul_div_cancel₀ _ hx.ne']
  ring

theorem F_bounds (ht : 3 ≤ t) (T : Table) (A : Edge) : 0 ≤ T.F t A ∧ T.F t A ≤ 1 := by
  have hx : 0 < x t := by linarith [(phase_bounds ht).1]
  have hq : 0 < 1-x t := by linarith [(phase_bounds ht).2,(probs ht).2.2,(probs ht).1]
  rw [F_formula ht]
  exact ⟨add_nonneg (mul_nonneg hx.le (flag_nonneg _)) (mul_nonneg hq.le (flag_nonneg _)),
    (add_le_add (mul_le_of_le_one_right hx.le (flag_le_one _))
      (mul_le_of_le_one_right hq.le (flag_le_one _))).trans_eq (by ring)⟩

theorem F_mean (ht : 3 ≤ t) (T : Table) (V : Edge) :
    bern (p t) V (T.F t) = T.value t V := by
  rw [show T.F t = _ from funext (T.F_formula ht),bern_add,bern_mul,bern_mul]
  unfold value prob; ring

theorem F_mono (ht : 3 ≤ t) (T : Table) {X Y : Edge} (hb : T.B X → T.B Y)
    (hk : T.K X → T.K Y) : T.F t X ≤ T.F t Y := by
  have hx : 0 < x t := by linarith [(phase_bounds ht).1]
  have hq : 0 < 1-x t := by linarith [(phase_bounds ht).2,(probs ht).2.2,(probs ht).1]
  rw [F_formula ht,F_formula ht]
  have hm {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
    by_cases hp : P
    · rw [flag_of _ hp,flag_of _ (h hp)]
    · exact (flag_not _ hp).le.trans (flag_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left (hm hb) hx.le)
    (mul_le_mul_of_nonneg_left (hm hk) hq.le)

theorem allocation (hs : 3 ≤ s) (hl : T.Legal V (s+1)) (hn : Below V T.K T.B)
    (hy : Y ⊆ V) (hb : T.B Y) {D : Fin s → Edge} (hd : Partition (V \ Y) D) :
    1 ≤ ∑ i, (1-T.F (s+1) (D i)) := by
  have ht : 3 ≤ s+1 := by omega
  by_cases h : ∀ i, T.B (D i)
  · have hk (i : Fin s) : ¬ T.K (D i) := by
      intro hki
      obtain ⟨j,hj⟩ := hl.partition (hd.cons hy) i.succ hki
      cases j using Fin.cases with
      | zero => exact hj hb
      | succ j => exact hj (h j)
    have he (i) : T.F (s+1) (D i) = x (s+1) := by
      rw [F_formula ht,flag_of _ (h i),flag_not _ (hk i),mul_one,mul_zero,add_zero]
    simp_rw [he]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using mass_lower hs
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hk := mt (hn (D i) ((hd.sub i).trans (sdiff_subset ..))) hi
  apply le_trans _ (single_le_sum (s := univ) (f := fun j => 1-T.F (s+1) (D j))
    (fun j _ => sub_nonneg.mpr (T.F_bounds ht _).2) (mem_univ i))
  rw [F_formula ht,flag_not _ hi,flag_not _ hk,mul_zero,mul_zero,add_zero,sub_zero]

def headMiss (T : Table) (s : ℕ) (H : Edge) (A : Edge) :=
  p s * ∑ i ∈ H, (1-T.F (s+1) (insert i A))

theorem allocate_head (hs : 3 ≤ s) (hl : T.Legal V (s+1)) (hn : Below V T.K T.B)
    (hH : H ⊆ V) (hh : #H = s) (hy : Y ⊆ V \ H) (hb : T.B Y) :
    p s ≤ disjointAvg (p s) (V \ H) (T.headMiss s H) Y := by
  let e := (equivFinOfCardEq hh).symm
  let f (i : Fin s) (A : Edge) := 1-T.F (s+1) (insert (e i).val A)
  have h : 1 ≤ ∑ i, bern (p s) ((V \ H) \ Y) (f i) := by
    apply partition_average_rows (by omega)
    intro A ha
    let D := fun i : Fin s => insert (e i).val (A i)
    have hs' (i : Fin s) : D i ⊆ V \ Y := by
      refine insert_subset (mem_sdiff.mpr ⟨hH (e i).property,fun hx =>
        (mem_sdiff.mp (hy hx)).2 (e i).property⟩) ?_
      exact (ha.sub i).trans (sdiff_subset_sdiff (sdiff_subset ..) (Subset.refl _))
    have he (i j : Fin s) : (e i).val ∉ A j := fun hx =>
      (mem_sdiff.mp (mem_sdiff.mp (ha.sub j hx)).1).2 (e i).property
    have hd : Pairwise fun i j => Disjoint (D i) (D j) := by
      intro i j hij
      have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
      exact disjoint_insert_left.mpr ⟨fun h => (mem_insert.mp h).elim hne (he i j),disjoint_insert_right.mpr ⟨he _ _,ha.disj hij⟩⟩
    have hc : ∑ i, #(D i) = #(V \ Y) := by
      have heq (i) : #(D i) = #(A i)+1 := card_insert_of_notMem (he i i)
      simp_rw [heq]
      rw [sum_add_distrib,ha.size,card_sdiff_of_subset hy,card_sdiff_of_subset hH,hh,
        card_sdiff_of_subset (hy.trans (sdiff_subset ..))]
      have hh' := card_le_card hy
      rw [card_sdiff_of_subset hH,hh] at hh'
      have := card_le_card hH
      simp; omega
    exact allocation hs hl hn (hy.trans (sdiff_subset ..)) hb (show Partition (V \ Y) D from ⟨hs',hd,hc⟩)
  unfold disjointAvg headMiss
  rw [bern_mul,bern_sum (f := fun i A => 1 - T.F (s+1) (insert i A))]
  apply le_mul_of_one_le_right (probs hs).1.le
  rw [← sum_coe_sort H,← Equiv.sum_comp e]
  exact h

end Table
end
end FixT
