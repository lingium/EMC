module

public import LargeKT.Maximal

/-! Product probabilities for the counts in a disjoint partition. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace LargeKT.Bridge

noncomputable section

variable {ι : Type} {I : ι → Edge} {p : ℝ}

theorem bern_count (U : Edge) (p : ℝ) (c : ℕ) :
    bern p U (fun E => flag (#E = c)) = binWeight #U p c := by
  classical
  have hid : {E ∈ U.powerset | #E = c} = U.powersetCard c := by ext; simp
  rw [bern]
  simp only [flag, mul_ite, mul_one, mul_zero, ← sum_filter, hid]
  unfold weight
  rw [sum_powersetCard c U (fun j => p^j * (1-p)^(#U-j)), nsmul_eq_mul, binWeight]
  ring

theorem bern_union_product {U V : Edge} (hd : Disjoint U V) (p : ℝ) (f g : Edge → ℝ) :
    bern p (U ∪ V) (fun E => f (E ∩ U) * g (E ∩ V)) = bern p U f * bern p V g := by
  rw [split_bern hd, mul_comm, ← bern_mul]
  apply bern_congr
  intro A ha
  rw [mul_comm, ← bern_mul]
  apply bern_congr
  intro B hb
  rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.mpr ha,
    inter_eq_left.mpr hb, disjoint_iff_inter_eq_empty.mp (hd.mono_left ha),
    disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hb), union_empty, empty_union]

def profile (I : ι → Edge) (E : Edge) (i : ι) := #(E ∩ I i)

theorem joint_count (hd : Pairwise (fun i j => Disjoint (I i) (I j)))
    (p : ℝ) (S : Finset ι) (c : ι → ℕ) :
    bern p (S.biUnion I) (fun E => flag (∀ i ∈ S, profile I E i = c i)) =
      ∏ i ∈ S, binWeight #(I i) p (c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [flag, bern_one]
  | @insert i S hi ih =>
    have hdis : Disjoint (I i) (S.biUnion I) := by
      apply disjoint_left.mpr
      intro x hx h
      obtain ⟨j, hj, hjx⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (hd (ne_of_mem_of_not_mem hj hi).symm) hx hjx
    rw [biUnion_insert, prod_insert hi, ← ih, ← bern_count, ← bern_union_product hdis]
    apply bern_congr
    intro E _
    have he (j) (hj : j ∈ S) : profile I (E ∩ S.biUnion I) j = profile I E j := by
      rw [profile, profile, inter_assoc, inter_eq_right.mpr (subset_biUnion_of_mem I hj)]
    have hiff : (∀ j ∈ insert i S, profile I E j = c j) ↔
        #(E ∩ I i) = c i ∧ ∀ j ∈ S, profile I (E ∩ S.biUnion I) j = c j := by
      rw [forall_mem_insert]
      exact and_congr Iff.rfl (forall_congr' (fun j => forall_congr' (fun hj => by rw [he j hj])))
    simp only [flag, hiff]
    split_ifs <;> norm_num
    all_goals tauto

variable [Fintype ι]

theorem bern_profile {U : Edge} (hU : univ.biUnion I = U)
    (hd : Pairwise (fun i j => Disjoint (I i) (I j))) (p : ℝ) (c : ι → ℕ) :
    bern p U (fun E => flag (profile I E = c)) = ∏ i, binWeight #(I i) p (c i) := by
  rw [← hU, ← joint_count hd]
  exact bern_congr fun E _ => by simp [funext_iff]

def box (I : ι → Edge) (p : ℝ) (c : ι → ℕ) : Set (ι → ℝ) :=
  Set.univ.pi (fun i => cell #(I i) p (c i))

theorem measurable_box (I : ι → Edge) (p : ℝ) (c : ι → ℕ) : MeasurableSet (box I p c) :=
  MeasurableSet.univ_pi (fun _ => measurable_cell ..)

omit [Fintype ι] in
theorem disjoint_box (I : ι → Edge) (p : ℝ) : Pairwise (fun c d => Disjoint (box I p c) (box I p d)) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  intro x hx hx'
  apply hcd
  funext i
  exact Classical.byContradiction fun h =>
    Set.disjoint_left.mp (disjoint_cells #(I i) p h)
      (hx i (Set.mem_univ _)) (hx' i (Set.mem_univ _))

theorem box_mass (I : ι → Edge) (p : ℝ) (c : ι → ℕ) :
    (Measure.pi (fun _ : ι => Heat.γ)).real (box I p c) =
      ∏ i, Heat.γ.real (cell #(I i) p (c i)) := by
  rw [measureReal_def, box, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

def noise (p : ℝ) (I : ι → Edge) (W : ι → ℝ) (i : ι) :=
  (#(I i) * p + 3*(#(I i)*p)^2) / (W i)^4

def distortion (p : ℝ) (I : ι → Edge) (W : ι → ℝ) (i : ι) :=
  localError (#(I i)*p) (W i)

omit [Fintype ι] in
private theorem loss_prod {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 1) (S : Finset ι) :
    1 - ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1-a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hb i)))
    linarith [mul_nonneg (ha i) (sum_nonneg (s := S) (fun j _ => ha j))]

theorem profile_lower {U : Edge} (hU : univ.biUnion I = U)
    (hd : Pairwise (fun i j => Disjoint (I i) (I j))) (hp : 0 < p) (hp' : p ≤ 1/2)
    {W : ι → ℝ} (hw : ∀ i, 1 ≤ W i) (hsize : ∀ i, 2 * W i ≤ #(I i) * p)
    (he : (∑ i, distortion p I W i) ≤ 1) (c : ι → ℕ)
    (hc : ∀ i, |(c i : ℝ) - #(I i)*p| ≤ W i) :
    (1 - ∑ i, distortion p I W i) * bern p U (fun E => flag (profile I E = c)) ≤
      (Measure.pi (fun _ : ι => Heat.γ)).real (box I p c) := by
  have hn (i) : 0 ≤ distortion p I W i := by
    have := hw i
    unfold distortion localError
    positivity
  have hl (i) : distortion p I W i ≤ 1 :=
    (single_le_sum (fun j _ => hn j) (mem_univ i)).trans he
  have hbin (i) : 0 ≤ binWeight #(I i) p (c i) := by
    have : 0 ≤ 1-p := by linarith
    unfold binWeight
    positivity
  rw [box_mass, bern_profile hU hd]
  apply (mul_le_mul_of_nonneg_right (loss_prod hn hl univ) (prod_nonneg (fun i _ => hbin i))).trans
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (sub_nonneg.mpr (hl i)) (hbin i))
    (fun i _ => cell_lower hp hp' (hw i) (hsize i) (hc i))

theorem grid_transfer {U : Edge} (hU : univ.biUnion I = U)
    (hd : Pairwise (fun i j => Disjoint (I i) (I j))) (hp : 0 < p) (hp' : p ≤ 1/2)
    {W : ι → ℝ} (hw : ∀ i, 1 ≤ W i) (hsize : ∀ i, 2 * W i ≤ #(I i) * p)
    (he : (∑ i, distortion p I W i) ≤ 1) {P : Edge → Prop} {Z : Set (ι → ℝ)}
    (h : ∀ E ⊆ U, P E → (∀ i, ¬ crosses p (I i) (W i) E) → box I p (profile I E) ⊆ Z) :
    bern p U (fun E => flag (P E)) ≤ (Measure.pi (fun _ : ι => Heat.γ)).real Z +
      (∑ i, noise p I W i) + ∑ i, distortion p I W i := by
  classical
  let G := fun E => P E ∧ ∀ i, ¬ crosses p (I i) (W i) E
  let T := (U.powerset.filter G).image (profile I)
  let μ := Measure.pi (fun _ : ι => Heat.γ)
  let e := ∑ i, distortion p I W i
  have hp1 : p ≤ 1 := by linarith
  have hsub (i) : I i ⊆ U := hU ▸ subset_biUnion_of_mem I (mem_univ i)
  have herr : 0 ≤ e := by
    apply sum_nonneg
    intro i _
    have := hw i
    unfold distortion localError
    positivity
  have hmass : (1-e) * bern p U (fun E => flag (G E)) ≤ μ.real Z := by
    let cells := ⋃ c ∈ T, box I p c
    have hinc : cells ⊆ Z := by
      intro x hx
      obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨E, he', rfl⟩ := mem_image.mp hc
      obtain ⟨hE, hpE, hgood⟩ := mem_filter.mp he'
      exact h E (mem_powerset.mp hE) hpE hgood hx
    apply le_trans _ (measureReal_mono hinc)
    rw [show cells = _ from rfl, measureReal_biUnion_finset
      (fun _ _ _ _ hne => disjoint_box I p hne) (fun _ _ => measurable_box ..)]
    have hB : bern p U (fun E => flag (G E)) ≤
        ∑ c ∈ T, bern p U (fun E => flag (profile I E = c)) := by
      rw [← bern_sum]
      apply bern_le hp.le hp1
      intro E hE
      by_cases hg : G E
      · have hm : profile I E ∈ T := mem_image.mpr ⟨E, mem_filter.mpr
          ⟨mem_powerset.mpr hE, hg⟩, rfl⟩
        rw [flag_of _ hg]
        exact le_trans (flag_of _ rfl).ge (single_le_sum
          (f := fun c => flag (profile I E = c)) (fun _ _ => flag_nonneg _) hm)
      · rw [flag_not _ hg]
        exact sum_nonneg fun _ _ => flag_nonneg _
    apply (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr he)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro c hc
    apply profile_lower hU hd hp hp' hw hsize he
    intro i
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hc
    have hgood := (mem_filter.mp hE).2.2 i
    have hi : I i ⊆ range (U.sup id + 1) :=
      fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hsub i hx)))
    have hb := le_of_not_gt (show ¬W i < |process p (I i) (E ∩ I i) (U.sup id + 1)| from
      fun hx => hgood ⟨_, hx⟩)
    rwa [process, inter_eq_left.mpr hi, inter_eq_left.mpr ((inter_subset_right ..).trans hi)] at hb
  have hG : bern p U (fun E => flag (G E)) ≤ 1 :=
    (bern_le hp.le hp1 (g := fun _ => 1) (fun _ _ => flag_le_one _)).trans_eq (bern_one ..)
  have hA : bern p U (fun E => flag (P E)) ≤
      bern p U (fun E => flag (G E) + ∑ i, flag (crosses p (I i) (W i) E)) := by
    apply bern_le hp.le hp1
    intro E _
    by_cases hgood : ∀ i, ¬ crosses p (I i) (W i) E
    · rw [show G E = P E by exact propext ⟨And.left, fun h => ⟨h, hgood⟩⟩]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => flag_nonneg _)
    push Not at hgood
    obtain ⟨i, hi⟩ := hgood
    apply (flag_le_one _).trans
    apply le_add_of_nonneg_of_le (flag_nonneg _)
    exact (flag_of _ hi).ge.trans (single_le_sum
      (f := fun j => flag (crosses p (I j) (W j) E)) (fun _ _ => flag_nonneg _) (mem_univ i))
  rw [bern_add, bern_sum] at hA
  have hnoise : ∑ i, bern p U (fun E => flag (crosses p (I i) (W i) E)) ≤ ∑ i, noise p I W i :=
    sum_le_sum fun i _ => maximal_in_ground hp.le hp1 (by linarith [hw i]) (hsub i)
  change _ ≤ μ.real Z + _ + e
  linarith [mul_le_mul_of_nonneg_left hG herr]

end

end LargeKT.Bridge
