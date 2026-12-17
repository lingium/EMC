module

public import FixT.SpreadConditional

/-! The unrestricted full slopes outside H are precisely the slopes of
the tail signal. Pinning one more point costs at most 1/q. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Spread
noncomputable section
variable {V H : Edge} {T : Table} {i j s : ℕ}

theorem outside_decomp (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (T : Table) (i : ℕ)
    (_hi : i ∉ H) :
    bern (p (s+1)) V (fun A => T.F (s+1) (insert i A)) =
      x (s+1) + baseMass s * bern (p (s+1)) (V \ H) (fun A => signal s T H 1 (insert i A)) := by
  have he := split_bern (show Disjoint (V \ H) H from disjoint_sdiff_self_left)
    (p (s+1)) (fun A => T.F (s+1) (insert i A))
  rw [sdiff_union_of_subset hH] at he
  rw [he,← bern_mul,← bern_const (p (s+1)) (V \ H) (x (s+1)),← bern_add]
  apply bern_congr
  intro A _
  simp only [← insert_union,average_head hs hh,signal,one_mul]

theorem slope_signal (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (T : Table)
    (hi : i ∈ V \ H) :
    Cube.slope (p (s+1)) (V \ H) (signal s T H 1) i =
      Cube.slope (p (s+1)) V (T.tilt (odds (s+1))) i := by
  let z := p (s+1)
  let W := V \ H
  have hg := (LogComparison.group_pos hs).2
  have hih := (mem_sdiff.mp hi).2
  have hiv := (mem_sdiff.mp hi).1
  have he : W.erase i = V.erase i \ H := by
    ext; simp [W];tauto
  have hh' : H ⊆ V.erase i := fun j hj => mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hih,hH hj⟩
  have h₁ := outside_decomp hs hh' hh T i hih
  rw [← he] at h₁
  have h₂ := split_bern (show Disjoint W H from disjoint_sdiff_self_left) z (T.F (s+1))
  rw [show W ∪ H = V from sdiff_union_of_subset hH] at h₂
  have heq (A : Edge) : bern z H (fun D => T.F (s+1) (A ∪ D)) =
      x (s+1) + baseMass s*signal s T H 1 A := by
    unfold z signal
    rw [average_head hs hh,one_mul]
  simp_rw [heq,bern_add,bern_const,bern_mul] at h₂
  rw [Table.section_mean hi z,Table.section_mean hiv z] at h₁
  have h₃ : Cube.slope z V (T.F (s+1)) i =
      baseMass s * Cube.slope z V (T.tilt (odds (s+1))) i := by
    have he' : diff i (T.F (s+1)) = fun A =>
        baseMass s * diff i (T.tilt (odds (s+1))) A := by
      funext A
      rw [diff,diff,Table.F,Table.F,Trunc.mass_id]
      change _ = baseMass s * (T.J (s+1) (insert i A)-T.J (s+1) A)
      ring
    rw [Cube.slope,he',bern_mul,Cube.slope,mul_left_comm]
  change Cube.slope z W _ _ = _
  apply mul_left_cancel₀ hg.ne'
  unfold z at *
  linarith only [h₁,h₂,h₃]

theorem diff_sign (hs : 3 ≤ s) (h : Standard (s+1) V T) (hH : H ⊆ V)
    (hi : i ∈ V \ H) :
    ∃ e : ℝ, e^2 = 1 ∧ ∀ A ⊆ V \ H, 0 ≤ e*diff i (T.F (s+1)) A ∧
      0 ≤ -e*diff i (tail T s H) A := by
  have hiV := (mem_sdiff.mp hi).1
  have hiH := (mem_sdiff.mp hi).2
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have hb := (LogComparison.group_pos hs).2
  rcases h.unate i hiV with hup|hd
  · refine ⟨1,by norm_num,fun A ha => ?_⟩
    have h₁ := hup A (ha.trans (sdiff_subset ..))
    simp only [one_mul,neg_one_mul,neg_nonneg,diff,sub_nonneg,sub_nonpos]
    refine ⟨T.F_mono ht h₁.1 h₁.2,div_le_div_of_nonneg_right ?_ hb.le⟩
    refine bern_le hz.le hz'.le fun D hD => ?_
    have h₂ := hup (A ∪ D) (union_subset (ha.trans (sdiff_subset ..)) (hD.trans hH))
    rw [insert_union]
    split
    · exact le_rfl
    exact sub_le_sub le_rfl (T.F_mono ht h₂.1 h₂.2)
  · refine ⟨-1,by norm_num,fun A ha => ?_⟩
    have h₁ := hd A (ha.trans (sdiff_subset ..))
    simp only [neg_neg,one_mul,neg_one_mul,neg_nonneg,diff,sub_nonneg,sub_nonpos]
    refine ⟨T.F_mono ht h₁.1 h₁.2,div_le_div_of_nonneg_right ?_ hb.le⟩
    refine bern_le hz.le hz'.le fun D hD => ?_
    have h₂ := hd (A ∪ D) (union_subset (ha.trans (sdiff_subset ..)) (hD.trans hH))
    rw [insert_union]
    split
    · exact le_rfl
    exact sub_le_sub le_rfl (T.F_mono ht h₂.1 h₂.2)

end
end FixT.Spread
