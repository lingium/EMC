module

public import LargeKT.Bernoulli

/-! A fourth-moment maximal inequality via the first crossed prefix.
All expectations are finite sums. -/

@[expose] public section

open Finset

namespace LargeKT.Bridge

noncomputable section

def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem flag_of (P : Prop) (h : P) : flag P = 1 := by simp [flag,h]
theorem flag_not (P : Prop) (h : ¬P) : flag P = 0 := by simp [flag,h]
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
theorem flag_le_one (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

def process (p : ℝ) (U E : Edge) (i : ℕ) :=
  centeredCount p (U ∩ range i) (E ∩ range i)

def firstCross (p : ℝ) (U : Edge) (W : ℝ) (E : Edge) (j : ℕ) :=
  W < |process p U E j| ∧ ∀ i < j, |process p U E i| ≤ W

variable {p W : ℝ} {U : Edge}

private theorem future_fourth (hp : 0 ≤ p) (hp' : p ≤ 1) (V : Edge) (u : ℝ) :
    u^4 ≤ bern p V (fun B => (u + centeredCount p V B)^4) := by
  apply le_trans (b := bern p V (fun B => u^4 + 4*u^3 * centeredCount p V B))
  · rw [bern_add, bern_const, bern_mul, bern_mean, mul_zero, add_zero]
  apply bern_le hp hp'
  intro B _
  have h (v : ℝ) : u^4 + 4*u^3*v ≤ (u+v)^4 := by
    linarith [mul_nonneg (sq_nonneg v) (sq_nonneg (2*u+v)),
      mul_nonneg (sq_nonneg v) (sq_nonneg u)]
  exact h _

private theorem firstCross_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ W)
    (U : Edge) (j : ℕ) :
    W^4 * bern p U (fun E => flag (firstCross p U W E j)) ≤
      bern p U (fun E => flag (firstCross p U W E j) * (centeredCount p U E)^4) := by
  let A := U ∩ range j
  let B := U \ range j
  have hd : Disjoint A B := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have hu : A ∪ B = U := by unfold A B; rw [union_comm, sdiff_union_inter]
  have hsplit (f : Edge → ℝ) : bern p U f =
      bern p A (fun X => bern p B (fun Y => f (X ∪ Y))) := by
    rw [← split_bern hd, hu]
  rw [hsplit, hsplit _]
  rw [← bern_mul]
  apply bern_le hp hp'
  intro X hx
  have heq {Y} (hy : Y ⊆ B) : firstCross p U W (X ∪ Y) j = firstCross p U W X j := by
    have h (i) (hi : i ≤ j) : process p U (X ∪ Y) i = process p U X i := by
      have hyi : Disjoint Y (range i) := disjoint_left.mpr fun _ h h' =>
        (mem_sdiff.mp (hy h)).2 (range_mono hi h')
      rw [process, process, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hyi, union_empty]
    simp only [firstCross, h j le_rfl]
    exact propext (and_congr_right fun _ => forall_congr' (fun i =>
      forall_congr' (fun hi => by rw [h i (Nat.le_of_lt hi)])))
  let c := flag (firstCross p U W X j)
  have h₁ : bern p B (fun Y => flag (firstCross p U W (X ∪ Y) j)) = c := by
    exact (bern_congr (g := fun _ => c) fun Y hy => by rw [heq hy]).trans (bern_const ..)
  have h₂ : bern p B (fun Y => flag (firstCross p U W (X ∪ Y) j) * (centeredCount p U (X ∪ Y))^4)
      = c * bern p B (fun Y => (centeredCount p A X + centeredCount p B Y)^4) := by
    rw [← bern_mul]
    apply bern_congr
    intro Y hy
    rw [heq hy]
    have hcard := card_union_of_disjoint hd
    rw [hu] at hcard
    simp only [c, centeredCount, card_union_of_disjoint (hd.mono hx hy), hcard, Nat.cast_add]
    ring
  rw [h₁, h₂]
  by_cases h : firstCross p U W X j
  · rw [show c = 1 from flag_of _ h, mul_one, one_mul]
    have h' := h.1
    have hxj : X ⊆ range j := hx.trans (inter_subset_right ..)
    rw [process, inter_eq_left.mpr hxj] at h'
    have hpow := pow_le_pow_left₀ hw h'.le 4
    rw [Even.pow_abs (by decide : Even 4)] at hpow
    exact hpow.trans (future_fourth hp hp' _ _)
  · rw [show c = 0 from flag_not _ h, mul_zero, zero_mul]

def crosses (p : ℝ) (U : Edge) (W : ℝ) (E : Edge) :=
  ∃ i : ℕ, W < |process p U (E ∩ U) i|

theorem maximal (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 < W)
    (U : Edge) :
    bern p U (fun E => flag (crosses p U W E)) ≤ (#U * p + 3*(#U*p)^2) / W^4 := by
  classical
  let S := range (U.sup id + 2)
  have hbound : U ⊆ range (U.sup id + 1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) h))
  have hone (E : Edge) (hE : E ⊆ U) :
      ∑ j ∈ S, flag (firstCross p U W E j) = flag (crosses p U W E) := by
    unfold crosses
    rw [inter_eq_left.mpr hE]
    by_cases h : ∃ i, W < |process p U E i|
    · let j := Nat.find h
      have hj : W < |process p U E j| := Nat.find_spec h
      have hj' : ∀ i < j, |process p U E i| ≤ W :=
        fun _ hi => le_of_not_gt (Nat.find_min h hi)
      have hjs : j ∈ S := by
        have hle : j ≤ U.sup id + 1 := by
          by_contra! hlt
          have hu := hbound.trans (range_mono hlt.le)
          have he := hj' _ hlt
          rw [process, inter_eq_left.mpr hbound, inter_eq_left.mpr (hE.trans hbound)] at he
          rw [process, inter_eq_left.mpr hu, inter_eq_left.mpr (hE.trans hu)] at hj
          exact hj.not_ge he
        exact mem_range.mpr (Nat.lt_succ_of_le hle)
      rw [flag_of _ h, sum_eq_single_of_mem j hjs, flag_of _ (show firstCross p U W E j from
        ⟨hj, hj'⟩)]
      intro i _ hne
      apply flag_not
      intro hc
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact hc.1.not_ge (hj' i hl)
      · exact hj.not_ge (hc.2 j hl)
    · rw [flag_not _ h]
      exact sum_eq_zero fun j _ => flag_not _ (fun hc => h ⟨j, hc.1⟩)
  rw [le_div_iff₀ (pow_pos hw _), mul_comm]
  have heq : bern p U (fun E => flag (crosses p U W E)) =
      ∑ j ∈ S, bern p U (fun E => flag (firstCross p U W E j)) := by
    rw [← bern_sum]
    exact bern_congr fun E h => (hone E h).symm
  rw [heq, mul_sum]
  apply (sum_le_sum (s := S) (fun j _ => firstCross_bound hp hp' hw.le U j)).trans
  rw [← bern_sum]
  apply le_trans _ (bern_fourth hp hp' U)
  apply bern_le hp hp'
  intro E hE
  rw [← sum_mul, hone E hE]
  exact mul_le_of_le_one_left (by positivity) (flag_le_one _)

theorem maximal_in_ground (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 < W)
    {V : Edge} (h : V ⊆ U) :
    bern p U (fun E => flag (crosses p V W E)) ≤ (#V * p + 3*(#V*p)^2) / W^4 := by
  have hm := bern_marginal h p (fun E => flag (crosses p V W E))
  simp only [crosses, inter_assoc, inter_self] at hm
  exact hm.le.trans (maximal hp hp' hw V)

end

end LargeKT.Bridge
