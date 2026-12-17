module

public import FixT.SpreadParameters

/-! Conditional response on the part of the cube avoiding the head. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Spread
noncomputable section

def signal (s : ℕ) (T : Table) (H : Edge) (c : ℝ) (A : Edge) :=
  T.F (s+1) A - c*tail T s H A
def response (s : ℕ) (T : Table) (V H : Edge) :=
  Cube.response (p s) (V \ H) (signal s T H (factor s))

variable {s i : ℕ} {V H X A : Edge} {T : Table}

theorem mono (hs : 3 ≤ s) (hh : H ⊆ V) (hi : ∀ j ∈ H, T.Up V j)
    (ha : A ⊆ V \ H) {D E : Edge} (hd : D ⊆ H) (he : E ⊆ H) (hde : D ⊆ E) :
    T.F (s+1) (A ∪ D) ≤ T.F (s+1) (A ∪ E) := by
  have hstep (U : Edge) (hu : U ⊆ H) :
      T.F (s+1) (A ∪ D) ≤ T.F (s+1) ((A ∪ D) ∪ U) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i S _ ih =>
      have hS := (subset_insert i S).trans hu
      refine (ih hS).trans ?_
      rw [union_insert]
      have hn := hi i (hu (mem_insert_self ..)) ((A ∪ D) ∪ S)
        (union_subset (union_subset (ha.trans (sdiff_subset ..)) (hd.trans hh)) (hS.trans hh))
      exact T.F_mono (by omega) hn.1 hn.2
  simpa only [union_assoc,union_eq_right.mpr hde] using hstep E he

theorem tail_bounds (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (hi : ∀ j ∈ H, T.Up V j)
    (ha : A ⊆ V \ H) :
    0 ≤ tail T s H A ∧ tail T s H A ≤ odds (s+1)*(1-T.F (s+1) A) := by
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have hb := (LogComparison.group_pos hs).2
  constructor
  · apply div_nonneg _ hb.le
    refine (bern_const _ _ 0).ge.trans (bern_le hz.le hz'.le fun D _ => ?_)
    split
    · exact le_rfl
    exact sub_nonneg.mpr (T.F_bounds ht _).2
  have hmean : T.F (s+1) A ≤ bern (p (s+1)) H (fun D => T.F (s+1) (A ∪ D)) := by
    refine (bern_const (p (s+1)) H _).ge.trans (bern_le hz.le hz'.le fun D hd => ?_)
    simpa only [union_empty] using mono hs hH hi ha (empty_subset _) hd (empty_subset D)
  rw [average_head hs hh] at hmean
  rw [odds,Trunc.mass_id,div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith only [hmean,congrArg (fun t => t*T.F (s+1) A) (Trunc.mass_id s)]

theorem complement_upper (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (hi : ∀ j ∈ H, T.Up V j)
    (ha : A ⊆ V \ H) :
    bern (p s) H (fun D => 1-T.F (s+1) (A ∪ D)) ≤
      (1-p s)^s * (1-signal s T H (factor s) A) := by
  obtain ⟨hz,hz',he,hg,hu⟩ := conditional_bias hs
  have hzg : p (s+1) ≤ p s := by linarith only [he,mul_pos hg hz]
  have h := nonempty_rank (H := H) hz.le hzg hu (fun D => 1-T.F (s+1) (A ∪ D))
    (fun _ hd _ hd' hde => sub_le_sub le_rfl (mono hs hH hi ha hd hd' hde))
  rw [empty_weight hs hh,← Trunc.mass_id,sub_sub_cancel,hh] at h
  have ht : off T s H A = baseMass s*tail T s H A :=
    (mul_div_cancel₀ _ (LogComparison.group_pos hs).2.ne').symm
  have hx : 0 < x (s+1) := by linarith only [(phase_bounds (by omega : 3 ≤ s+1)).1]
  rw [split_empty,hh,union_empty,signal]
  apply le_of_mul_le_mul_left _ hx
  unfold off at ht
  rw [ht] at h
  linarith only [h,congrArg (fun t => t*tail T s H A) (factor_id hs)]

theorem high_on_positive (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hH : H ⊆ V) (hh : #H = s) (hi : ∀ j ∈ H, T.Up V j)
    (hx : X ⊆ V \ H) (hX : 0 < T.F (s+1) X) :
    level s ≤ response s T V H X := by
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  have hs' : 3 ≤ s+1 := by omega
  have hB : T.B X := by
    by_contra h
    have hk := mt (ht.nested X (hx.trans (sdiff_subset ..))) h
    simp [T.F_formula hs',flag,h,hk] at hX
  have hn := hu.mean_nonpos hs (ht.legal.section_legal (hx.trans (sdiff_subset ..)) hB)
    (fun Y hy => ht.nested Y (hy.trans (sdiff_subset ..)))
  have hb := (LogComparison.group_pos hs).2
  have hpoint (Y : Edge) : T.F (s+1) Y ≤ x (s+1)+baseMass s*T.J s Y := by
    rw [Table.F,Trunc.mass_id]
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (odds_strict hs).le (flag_nonneg _))) hb.le
  have hl : baseMass s ≤ bern (p s) (V \ X) (fun Y => 1-T.F (s+1) Y) := by
    rw [bern_sub,bern_one]
    have h := bern_le hg.le hg' (fun Y (_ : Y ⊆ V \ X) => hpoint Y)
    rw [bern_add,bern_const,bern_mul] at h
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos hb.le hn,Trunc.mass_id s]
  have hd : Disjoint ((V \ H) \ X) H := disjoint_sdiff_self_left.mono_left (sdiff_subset ..)
  have hid : ((V \ H) \ X) ∪ H = V \ X := by
    ext i
    simp only [mem_sdiff,mem_union]
    have h₁ : i ∈ H → i ∈ V := fun hi => hH hi
    have h₂ : i ∈ X → i ∉ H := fun h => (mem_sdiff.mp (hx h)).2
    tauto
  rw [← hid,split_bern hd] at hl
  have hh' := hl.trans (bern_le hg.le hg' (fun Y hY =>
    complement_upper hs hH hh hi (hY.trans (sdiff_subset ..))))
  rw [bern_mul,bern_sub,bern_one,← level_id hs] at hh'
  have hp : 0 < 1-p s := by linarith only [(probs hs).2.1,(probs hs).2.2]
  have h' := le_of_mul_le_mul_left hh' (pow_pos hp s)
  rw [response,Cube.response,disjointAvg,le_div_iff₀ hg]
  linarith only [h']

end
end FixT.Spread
