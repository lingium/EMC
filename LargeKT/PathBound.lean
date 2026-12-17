module

public import LargeKT.RankCoupling

/-! Interpolation of a nested rank coupling inside each block. -/

@[expose] public section

open Finset

namespace LargeKT.Bridge

noncomputable section

variable {M r k : ℕ} {A E L I U D : Edge} {W B p : ℝ}

def raw (p : ℝ) (D E : Edge) := centeredCount p D (E ∩ D)

theorem raw_union (hd : Disjoint L I) (p : ℝ) (E : Edge) :
    raw p (L ∪ I) E = raw p L E + raw p I E := by
  rw [raw, raw, raw, centeredCount, centeredCount, centeredCount,
    card_union_of_disjoint hd, inter_union_distrib_left,
    card_union_of_disjoint (hd.mono (inter_subset_right ..) (inter_subset_right ..))]
  push_cast
  ring

theorem raw_split (hL : L ⊆ D) (hD : D ⊆ L ∪ I) (hd : Disjoint L I)
    (p : ℝ) (E : Edge) : raw p D E = raw p L E + raw p (I ∩ D) E := by
  have he : L ∪ (I ∩ D) = D := by
    apply Subset.antisymm (union_subset hL (inter_subset_right ..))
    intro x hx
    exact mem_union.mpr ((mem_union.mp (hD hx)).imp id (fun h => mem_inter.mpr ⟨h,hx⟩))
  conv_lhs => rw [← he]
  exact raw_union (hd.mono_right (inter_subset_left (s₁ := I) (s₂ := D))) p E

theorem raw_not_cross (hn : ¬ crosses p I W E) {j : ℕ} :
    |raw p (I ∩ range j) E| ≤ W := by
  have h := le_of_not_gt (show ¬ W < |process p I (E ∩ I) j| from fun h => hn ⟨_,h⟩)
  simpa only [process, raw, inter_assoc] using h

theorem raw_whole (hn : ¬ crosses p I W E) : |raw p I E| ≤ W := by
  have hsub : I ⊆ range (I.sup id + 1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) h))
  have h := raw_not_cross (j := I.sup id + 1) hn
  rwa [inter_eq_left.mpr hsub] at h

def window (M j : ℕ) (rev : Bool) : Edge :=
  if rev then range M \ range j else range j

theorem raw_window (hn : ¬ crosses p I W E) (hi : I ⊆ range M) (rev : Bool) (j : ℕ) :
    |raw p (I ∩ window M j rev) E| ≤ 2*W := by
  have h := raw_not_cross (j := j) hn
  cases rev
  · exact h.trans (by linarith [abs_nonneg (raw p (I ∩ range j) E)])
  have he : raw p I E = raw p (I \ range j) E + raw p (I ∩ range j) E := by
    rw [← raw_union (disjoint_sdiff_self_left.mono_right (inter_subset_right ..)),
      sdiff_union_inter]
  have hw : I ∩ window M j true = I \ range j := by
    simp only [window, ↓reduceIte, ← inter_sdiff_assoc, inter_eq_left.mpr hi]
  rw [hw, eq_sub_of_add_eq he.symm]
  exact (abs_sub ..).trans (by linarith [raw_whole hn])

theorem rank_interpolate (hL : L ⊆ D) (hD : D ⊆ U)
    (hsize : #U ≤ #L + #I) (hn : A ⊆ E ∨ E ⊆ A) (hB : |(#A:ℝ) - #E| ≤ B)
    (h₁ : |fluct M L A - fluct M L E| ≤ W)
    (h₂ : |fluct M U A - fluct M U E| ≤ W) :
    |fluct M D A - fluct M D E| ≤ W + B / M * #I := by
  have hb : 0 ≤ B := (abs_nonneg _).trans hB
  have h₃ : (#D : ℝ) ≤ #L + (#I : ℝ) := by exact_mod_cast (card_le_card hD).trans hsize
  have h₄ : (#U : ℝ) ≤ #D + (#I : ℝ) := by
    have := card_le_card hL
    exact_mod_cast (show #U ≤ #D + #I by omega)
  have hmo {X Y : Edge} (h : X ⊆ Y) :
      |fluct M L Y - fluct M L X| ≤ W → |fluct M U Y - fluct M U X| ≤ W →
      (#Y : ℝ) - #X ≤ B → |fluct M D Y - fluct M D X| ≤ W + B / M * #I := by
    intro hl hu hxy
    rw [← fluct_sdiff h] at hl hu ⊢
    let Z := Y \ X
    let c := (#Z : ℝ) / M
    have hc : c ≤ B / M := div_le_div_of_nonneg_right (by
      unfold Z; rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]; exact hxy)
      (Nat.cast_nonneg _)
    have hc0 : 0 ≤ c := by unfold c; positivity
    have h1 : (#(Z ∩ L):ℝ) ≤ #(Z ∩ D) :=
      Nat.cast_le.mpr (card_le_card (inter_subset_inter_left hL))
    have h2 : (#(Z ∩ D):ℝ) ≤ #(Z ∩ U) :=
      Nat.cast_le.mpr (card_le_card (inter_subset_inter_left hD))
    change |(#(Z ∩ L) : ℝ) - c * #L| ≤ W at hl
    change |(#(Z ∩ U) : ℝ) - c * #U| ≤ W at hu
    change |(#(Z ∩ D) : ℝ) - c * #D| ≤ _
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hl).1, (abs_le.mp hu).2,
      mul_le_mul_of_nonneg_left h₃ hc0, mul_le_mul_of_nonneg_left h₄ hc0,
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) #I)]
  rcases hn with h | h
  · rw [abs_sub_comm] at h₁ h₂ hB ⊢
    exact hmo h h₁ h₂ ((le_abs_self _).trans hB)
  · exact hmo h h₁ h₂ ((le_abs_self _).trans hB)

theorem block_interpolation (hm : 0 < M) (he : E ⊆ range M)
    (hL : L ⊆ D) (hD : D ⊆ L ∪ I) (hd : Disjoint L I)
    (hn : A ⊆ E ∨ E ⊆ A) (hB : |(#A:ℝ) - #E| ≤ B)
    (hB' : |(#A:ℝ) - k| ≤ B)
    (h₁ : |fluct M L A - fluct M L E| ≤ W)
    (h₂ : |fluct M (L ∪ I) A - fluct M (L ∪ I) E| ≤ W)
    (hraw : |raw (k/(M:ℝ)) (I ∩ D) E| ≤ 2*W)
    {x y a b : ℝ} (hx : |raw (k/(M:ℝ)) L E - x| ≤ a)
    (hy : |raw (k/(M:ℝ)) (range M) E - y| ≤ b) :
    |fluct M D A - (x - (#L:ℝ)/M * y)| ≤ 3*W + 3*(B/M * #I) + a + (#L:ℝ)/M * b := by
  have hri := rank_interpolate hL hD (card_union_le ..) hn hB h₁ h₂
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have htot : raw (k/(M:ℝ)) (range M) E = (#E:ℝ) - k := by
    rw [raw, centeredCount, inter_eq_left.mpr he, card_range, mul_div_cancel₀ _ hM.ne']
  have hB0 : |(#E : ℝ) - k| ≤ 2*B := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hB, abs_le.mp hB']
  have hdiff : |((#D : ℝ) - #L) / M * ((#E : ℝ) - k)| ≤ 2*(B/M * #I) := by
    have h₃ : (#D:ℝ) ≤ #L + (#I:ℝ) := by
      exact_mod_cast (card_le_card hD).trans (card_union_le ..)
    have h₄ : (#L:ℝ) ≤ #D := Nat.cast_le.mpr (card_le_card hL)
    rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₄) hM.le)]
    apply (mul_le_mul (div_le_div_of_nonneg_right
      (show (#D:ℝ)-#L ≤ #I by linarith) hM.le) hB0 (abs_nonneg _) (by positivity)).trans_eq
    ring
  have hcent : fluct M D E = raw (k/(M:ℝ)) D E - (#D:ℝ)/M * ((#E:ℝ)-k) := by
    unfold raw centeredCount fluct
    ring
  have herr : |(#L:ℝ)/M * (raw (k/(M:ℝ)) (range M) E - y)| ≤ (#L:ℝ)/M * b := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (#L:ℝ)/M)]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  rw [htot] at herr
  rw [hcent, raw_split hL hD hd] at hri
  rw [abs_le] at hri herr hdiff hx hraw ⊢
  simp only [div_eq_mul_inv] at hri herr hdiff hx hraw ⊢
  constructor <;> linarith only [hri, herr, hdiff, hx, hraw]

theorem raw_partition {ι : Type} {I : ι → Edge} (S : Finset ι)
    (hd : Pairwise (fun i j => Disjoint (I i) (I j))) (p : ℝ) (E : Edge) :
    raw p (S.biUnion I) E = ∑ i ∈ S, raw p (I i) E := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [raw, centeredCount]
  | @insert i S hi ih =>
    have hdis : Disjoint (I i) (S.biUnion I) := by
      apply disjoint_left.mpr
      intro x hx h
      obtain ⟨j, hj, hjx⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (hd (ne_of_mem_of_not_mem hj hi).symm) hx hjx
    rw [biUnion_insert, raw_union hdis, ih, sum_insert hi]

theorem cumulative_error {ι : Type} {I : ι → Edge} (S : Finset ι)
    (hd : Pairwise (fun i j => Disjoint (I i) (I j))) {z : ι → ℝ}
    (hz : z ∈ box I p (profile I E)) :
    |raw p (S.biUnion I) E - ∑ i ∈ S, Real.sqrt (#(I i)*p*(1-p)) * z i| ≤ #S := by
  rw [raw_partition S hd, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (show ∑ _i ∈ S, (1 : ℝ) ≤ #S by simp)
  exact sum_le_sum fun i _ => cell_error (hz i (Set.mem_univ _))

end

end LargeKT.Bridge
