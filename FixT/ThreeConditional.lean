module

public import FixT.ThreeProjection
public import FixT.Extension

/-! Conditional inequalities before the spectral expansion. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

def indB (T : Table) (A : Edge) := flag (T.B A)
def indK (T : Table) (A : Edge) := flag (T.K A)
def indQ (T : Table) : TF := fun A D => indB T A * indB T D
def indP (T : Table) : TF := fun A D =>
  indK T A * indK T D + indB T A * indK T D + indK T A * indB T D

theorem symQ (T : Table) : Sym (indQ T) := fun _ _ => mul_comm ..
theorem symP (T : Table) : Sym (indP T) := by intro A D; unfold indP; ring

def gradF (T : Table) (i : ℕ) (A : Edge) :=
  12 * diff i (indB T) A + 6 * diff i (indK T) A

def gradG (V : Edge) (T : Table) (i : ℕ) (A : Edge) :=
  2 * cond (V.erase i) (markDiff i (indP T)) A - 2 * diff i (indK T) A - diff i (indB T) A

variable {V A : Edge} {T : Table} {i : ℕ}

private theorem legal_three (h : T.Legal V 3) (ha : A ⊆ V)
    (Y : Fin 2 → Edge) (hy : ∀ j, Y j ⊆ V \ A)
    (hd : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hb : T.B A) (hY : ∀ j, T.B (Y j)) :
    T.cost A + T.cost (Y 0) + T.cost (Y 1) ≤ #V := by
  have hu (j : Fin 2) := (hy j).trans (sdiff_subset ..)
  have hk (j : Fin 2) : Disjoint A (Y j) := disjoint_right.mpr
    fun _ he => (mem_sdiff.mp (hy j he)).2
  let X : Fin 3 → Edge := Fin.cons (α := fun _ => Edge) A Y
  have hsub : ∀ j, X j ⊆ V := by
    intro j
    cases j using Fin.cases
    · exact ha
    · exact hu _
  have hdis : Pairwise fun i j => Disjoint (X i) (X j) := by
    intro l r hne
    cases l using Fin.cases <;> cases r using Fin.cases
    · exact (hne rfl).elim
    · exact hk _
    · exact (hk _).symm
    · exact hd (fun he => hne (congrArg Fin.succ he))
  have hpos : ∀ j, T.B (X j) := by
    intro j
    cases j using Fin.cases
    · exact hb
    · exact hY _
  have hh := legal_iff_cost.mp h X hsub hdis hpos
  rw [Fin.sum_univ_succ,Fin.sum_univ_two] at hh
  simpa only [X, Fin.cons_zero, Fin.cons_succ, add_assoc] using hh

private theorem conditional_counts (h : Standard 3 V T) (hi : i ∈ V) (ha : A ⊆ V.erase i)
    (Y : Fin 2 → Edge) (hy : Partition (V.erase i \ A) Y) :
    ((T.K A ∨ T.K (insert i A)) →
      indK T (Y 0) + indB T (Y 0) + (indK T (Y 1) + indB T (Y 1)) ≤ 2) ∧
    ((T.B A ∨ T.B (insert i A)) → indK T (Y 0) + indK T (Y 1) ≤ 1) := by
  have hay := ha.trans (erase_subset ..)
  have haz := insert_subset hi hay
  have hy' (j : Fin 2) : Y j ⊆ V := (hy.sub j).trans ((sdiff_subset ..).trans (erase_subset ..))
  have hno (j : Fin 2) (hj : ¬T.B (Y j)) : indK T (Y j) = 0 ∧ indB T (Y j) = 0 :=
    ⟨flag_not _ (mt (h.nested _ (hy' j)) hj), flag_not _ hj⟩
  by_cases hY : ∀ j, T.B (Y j)
  · have hc (Z : Edge) (hz : Z = A ∨ Z = insert i A) (hb : T.B Z) :
        indK T Z + indK T (Y 0) + indK T (Y 1) ≤ 1 := by
      have hz' : A ⊆ Z := by rcases hz with rfl|rfl; exact Subset.refl _; exact subset_insert ..
      have hz'' : Z ⊆ insert i A := by rcases hz with rfl|rfl; exact subset_insert ..; exact Subset.refl _
      have hv (j : Fin 2) : Y j ⊆ V \ Z := by
        intro x hx
        obtain ⟨he,hne⟩ := mem_sdiff.mp (hy.sub j hx)
        exact mem_sdiff.mpr ⟨(mem_erase.mp he).2, fun h' =>
          hne ((mem_insert.mp (hz'' h')).resolve_left (mem_erase.mp he).1)⟩
      have ht := legal_three h.legal (hz''.trans haz) Y hv hy.disj hb hY
      have hh := hy.size
      rw [card_sdiff_of_subset ha,card_erase_of_mem hi,Fin.sum_univ_two] at hh
      have hai := card_le_card ha
      rw [card_erase_of_mem hi] at hai
      have := card_le_card hz'
      have := card_pos.mpr (show V.Nonempty from ⟨i,hi⟩)
      unfold Table.cost at ht
      have hh' : bonus (T.K Z) + bonus (T.K (Y 0)) + bonus (T.K (Y 1)) ≤ 1 := by omega
      have hid (X : Edge) : indK T X = (bonus (T.K X) : ℝ) := by
        by_cases hX : T.K X <;> simp [indK,flag,bonus,hX]
      rw [hid,hid,hid]
      exact_mod_cast hh'
    constructor
    · intro hk
      obtain ⟨Z,hz,hk'⟩ : ∃ Z, (Z = A ∨ Z = insert i A) ∧ T.K Z := by
        rcases hk with hk|hk
        · exact ⟨_,.inl rfl,hk⟩
        · exact ⟨_,.inr rfl,hk⟩
      have hzv : Z ⊆ V := hz.elim (fun he => he.symm ▸ hay) (fun he => he.symm ▸ haz)
      have hh := hc Z hz (h.nested Z hzv hk')
      rw [show indK T Z = 1 from flag_of _ hk'] at hh
      linarith only [hh,show indB T (Y 0) = 1 from flag_of _ (hY _),
        show indB T (Y 1) = 1 from flag_of _ (hY _)]
    · rintro (hA|hA)
      · linarith only [hc _ (.inl rfl) hA,show 0 ≤ indK T A from flag_nonneg _]
      · linarith only [hc _ (.inr rfl) hA,show 0 ≤ indK T (insert i A) from flag_nonneg _]
  push Not at hY
  obtain ⟨j,hj⟩ := hY
  have h₁ (j) : indK T (Y j) ≤ 1 := flag_le_one _
  have h₂ (j) : indB T (Y j) ≤ 1 := flag_le_one _
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    constructor <;> intro _ <;> linarith only [(hno _ hj).1,(hno _ hj).2,h₁ 0,h₁ 1,h₂ 0,h₂ 1]

private theorem signed_diff (h : Standard 3 V T) (hi : i ∈ V) :
    ∃ s : ℝ, s*s = 1 ∧ ∀ A ⊆ V.erase i,
      0 ≤ s*diff i (indK T) A ∧ 0 ≤ s*diff i (indB T) A := by
  have hf {a b : Prop} (h : a → b) : flag a ≤ flag b := by
    by_cases ha : a
    · rw [flag_of _ ha,flag_of _ (h ha)]
    · rw [flag_not _ ha]; exact flag_nonneg _
  rcases h.unate i hi with h|h
  · refine ⟨1, by norm_num, fun A ha => ?_⟩
    have hh := h A (ha.trans (erase_subset ..))
    rw [one_mul,one_mul]
    exact ⟨sub_nonneg.mpr (hf hh.2),sub_nonneg.mpr (hf hh.1)⟩
  · refine ⟨-1, by norm_num, fun A ha => ?_⟩
    have hh := h A (ha.trans (erase_subset ..))
    rw [neg_one_mul,neg_one_mul,diff,diff,neg_sub,neg_sub]
    exact ⟨sub_nonneg.mpr (hf hh.2),sub_nonneg.mpr (hf hh.1)⟩

theorem signed_gradients (h : Standard 3 V T) (hi : i ∈ V) :
    ∃ s : ℝ, s*s = 1 ∧ ∀ A ⊆ V.erase i,
      0 ≤ s*gradF T i A ∧ s*gradG V T i A ≤ 0 := by
  obtain ⟨s,hs,hsgn⟩ := signed_diff h hi
  refine ⟨s,hs,?_⟩
  intro A ha
  obtain ⟨hk,hb⟩ := hsgn A ha
  constructor
  · unfold gradF
    linarith only [hk,hb]
  let f := fun D => -s * markDiff i (indP T) A D
  let c := -2*(s*diff i (indK T) A) - s*diff i (indB T) A
  have hh : c ≤ (↑(2 : ℕ) : ℝ)*bern (p 2) (V.erase i \ A) f := by
    apply partition_average (by decide)
    intro Y hY
    obtain ⟨he,hb'⟩ := conditional_counts h hi ha Y hY
    have h₁ : s*diff i (indK T) A *
        (indK T (Y 0) + indB T (Y 0) + (indK T (Y 1) + indB T (Y 1))) ≤
        s*diff i (indK T) A * 2 := by
      by_cases hc : T.K A ∨ T.K (insert i A)
      · exact mul_le_mul_of_nonneg_left (he hc) hk
      push Not at hc
      simp [diff,indK,flag_not _ hc.1,flag_not _ hc.2]
    have h₂ : s*diff i (indB T) A * (indK T (Y 0) + indK T (Y 1)) ≤
        s*diff i (indB T) A * 1 := by
      by_cases hc : T.B A ∨ T.B (insert i A)
      · exact mul_le_mul_of_nonneg_left (hb' hc) hb
      push Not at hc
      simp [diff,indB,flag_not _ hc.1,flag_not _ hc.2]
    rw [Fin.sum_univ_two]
    unfold f c markDiff indP diff at *
    linarith only [h₁,h₂]
  unfold f c at hh
  rw [Nat.cast_ofNat,show p 2 = 1/2 by norm_num [p],bern_mul] at hh
  unfold gradG cond
  linarith only [hh]

theorem conditional_orthogonal (hn : Below V T.K T.B) :
    pair (p 3) V (fun A => -4 * cond V (indQ T) A + 12 * cond V (indP T) A)
      (fun A => disjointAvg (1/2) V (indB T) A - cond V (indQ T) A) = 0 := by
  unfold pair
  refine Eq.trans ?_ (bern_const (p 3) V 0)
  apply bern_congr
  intro A ha
  dsimp only
  by_cases h : T.B A
  · have he : cond V (indQ T) A = disjointAvg (1/2) V (indB T) A := by
      apply bern_congr
      intro D _
      rw [indQ,show indB T A = 1 from flag_of _ h,one_mul]
    rw [he,sub_self,mul_zero]
  · have hk : indK T A = 0 := flag_not _ (mt (hn _ ha) h)
    have hb : indB T A = 0 := flag_not _ h
    have hq : cond V (indQ T) A = 0 := by
      refine Eq.trans ?_ (bern_const (1/2) (V \ A) 0)
      exact bern_congr fun D _ => by rw [indQ,hb,zero_mul]
    have hp : cond V (indP T) A = 0 := by
      refine Eq.trans ?_ (bern_const (1/2) (V \ A) 0)
      exact bern_congr fun D _ => by simp [indP,hb,hk]
    rw [hp,hq]
    ring

end
end FixT.Three
