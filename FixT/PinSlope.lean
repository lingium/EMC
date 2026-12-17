module

public import FixT.Pin

/-! Comparing slopes by their one-sections and controlling the first omitted point. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

variable {V H : Edge} {T : Table} {s i j : ℕ}

def Table.full (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  Cube.slope (p (s+1)) V (T.tilt (odds (s+1))) i

theorem Table.full_identity (hs : 3 ≤ s) (hi : i ∈ V) (T : Table) :
    bern (p (s+1)) (V.erase i) (fun A => T.F (s+1) (insert i A)) =
      T.value (s+1) V + baseMass s*T.full s V i := by
  have ht : 3 ≤ s+1 := by omega
  rw [section_mean hi,F_mean ht,full]
  have hb : 1-x (s+1) = baseMass s := by simp [baseMass,x]
  have he : diff i (T.F (s+1)) = fun A => baseMass s*diff i (T.tilt (odds (s+1))) A := by
    funext A
    unfold diff F J tilt
    rw [hb]
    ring
  unfold Cube.slope
  rw [he,bern_mul]
  ring

theorem singleton_compare (hs : 3 ≤ s) {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V)
    (hij : i ≠ j) (hb : Priority V T.B i j) (hk : Priority V T.K i j) :
    T.full s V j ≤ T.full s V i := by
  have ht : 3 ≤ s+1 := by omega
  let W := (V.erase i).erase j
  have hh : insert i W = V.erase j := by unfold W;rw [erase_right_comm,
    insert_erase (mem_erase.mpr ⟨hij,hi⟩)]
  have hh' : insert j W = V.erase i := insert_erase (mem_erase.mpr ⟨hij.symm,hj⟩)
  have hn : i ∉ W := notMem_mono (erase_subset ..) (notMem_erase i V)
  have hn' : j ∉ W := notMem_erase j (V.erase i)
  obtain ⟨hz,hq,hzq⟩ := probs ht
  apply (mul_le_mul_iff_right₀ (LogComparison.group_pos hs).2).mp
  apply (add_le_add_iff_left (T.value (s+1) V)).mp
  rw [← T.full_identity hs hj,← T.full_identity hs hi,← hh,← hh',
    bern_insert hn,bern_insert hn']
  refine bern_le hz.le (by linarith) fun A ha => ?_
  have him := notMem_mono ha hn
  have hjm := notMem_mono ha hn'
  have hA := ha.trans ((erase_subset ..).trans (erase_subset ..))
  rw [insert_comm j i]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (T.F_mono ht (hb A hA him hjm) (hk A hA him hjm)) (by linarith)) le_rfl

theorem F_restrict (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s)
    (f : Edge → ℝ) (hf : ∀ A, f A ≤ 1) :
    bern (p (s+1)) V f ≤ x (s+1)+baseMass s*bern (p (s+1)) (V \ H) f := by
  obtain ⟨hp,hq,hpq⟩ := probs (by omega : 3 ≤ s+1)
  have h := split_bern (show Disjoint (V \ H) H from disjoint_sdiff_self_left) (p (s+1)) f
  rw [sdiff_union_of_subset hH] at h
  rw [h,← bern_mul,← bern_const (p (s+1)) (V \ H) (x (s+1)),← bern_add]
  refine bern_le hp.le (by linarith) fun A _ => ?_
  let F := fun X => 1-f (A ∪ X)
  have he := small_sections hs hh (f := F) (fun X => sub_nonneg.mpr (hf _))
  have hn := mul_nonneg (LogComparison.group_pos hs).2.le (mul_nonneg (probs hs).1.le
    (sum_nonneg (s := H) (f := fun i => F {i}) (fun _ _ => sub_nonneg.mpr (hf _))))
  unfold F at he hn
  rw [bern_sub,bern_one,union_empty] at he
  rw [show x (s+1) = 1-baseMass s by simp [baseMass,x]]
  linarith only [he,hn]

theorem pin_bound (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (hi : i ∈ V)
    (hi' : i ∉ H) (T : Table) :
    T.value (s+1) V + baseMass s*T.full s V i ≤
      x (s+1) + baseMass s*(T.pin i).value (s+1) (pinned V H i) := by
  have ht : 3 ≤ s+1 := by omega
  rw [← T.full_identity hs hi,Table.F_pin _ _ ht]
  exact F_restrict hs (show H ⊆ V.erase i from fun j hj =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hi',hH hj⟩) hh _ (fun A => (T.F_bounds ht _).2)

theorem Table.full_range (hs : 3 ≤ s) (hi : i ∈ V) (T : Table) :
    T.full s V i ≤ 1/baseMass s := by
  have hb := (LogComparison.group_pos hs).2
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have he := T.full_identity hs hi
  have hl : 0 ≤ T.value (s+1) V := by
    rw [← T.F_mean ht]
    exact (bern_const ..).ge.trans (bern_le hp.le (by linarith) fun _ _ => (T.F_bounds ht _).1)
  have hu : bern (p (s+1)) (V.erase i) (fun A => T.F (s+1) (insert i A)) ≤ 1 :=
    (bern_le hp.le (by linarith) fun _ _ => (T.F_bounds ht _).2).trans_eq (bern_one ..)
  rw [le_div_iff₀ hb]
  linarith only [he,hl,hu]

end
end FixT
