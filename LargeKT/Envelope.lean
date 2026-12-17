module

public import LargeKT.Profiles
public import LargeKT.Selection

/-! From density bounds on finitely many fibers to scalar success probabilities.
The same counting lemma applies to the low-score event. -/

@[expose] public section

open Finset Filter Topology MeasureTheory

namespace LargeKT

noncomputable section

def success (σ z : ℝ) : ℝ :=
  if 0 < σ then normalCDF (z / σ) else if 0 ≤ z then 1 else 0

theorem success_nonneg (σ z : ℝ) : 0 ≤ success σ z := by
  unfold success
  split
  · exact measureReal_nonneg
  split <;> norm_num

theorem success_le_one (σ z : ℝ) : success σ z ≤ 1 := by
  unfold success
  split
  · linarith [normalCDF_neg (z / σ),
      (show 0 ≤ normalCDF (-(z / σ)) from measureReal_nonneg)]
  split <;> norm_num

theorem success_lower {σ z a : ℝ} (hs : 0 ≤ σ) (h : σ * a < z) :
    normalCDF a ≤ success σ z := by
  unfold success
  split
  · rename_i hσ
    exact normalCDF_strictMono.monotone ((le_div_iff₀ hσ).mpr (by linarith))
  · rename_i hσ
    have he : σ = 0 := by linarith
    rw [he, zero_mul] at h
    rw [ite_eq_left h.le]
    linarith [normalCDF_neg a, (show 0 ≤ normalCDF (-a) from measureReal_nonneg)]

theorem success_upper {σ z a : ℝ} (hs : 0 ≤ σ) (h : z < σ * a) :
    success σ z ≤ normalCDF a := by
  unfold success
  split
  · rename_i hσ
    exact normalCDF_strictMono.monotone ((div_le_iff₀ hσ).mpr (by linarith))
  · rename_i hσ
    have he : σ = 0 := by linarith
    rw [he, zero_mul] at h
    rw [ite_eq_right (not_le.mpr h)]
    exact measureReal_nonneg

variable {T : Type*} [Fintype T] {S F : Family} {blocks : T → Family} {ε δ : ℝ}

/-- The blocks need not cover the whole slice. The exceptional mass counts
only actual edges omitted by the blocks. -/
theorem count_grouped (hn : S.Nonempty) (hf : F ⊆ S)
    (hs : ∀ i, blocks i ⊆ S) (hd : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    (hbad : (#(F \ univ.biUnion blocks) : ℝ) ≤ δ * #S)
    (hε : 0 ≤ ε) (v : Edge → ℝ) (hv : ∀ E, 0 ≤ v E)
    (h : ∀ i, (#(blocks i ∩ F) : ℝ) ≤ ∑ E ∈ blocks i, (v E + ε)) :
    mass S F ≤ δ + ε + av S v := by
  classical
  let U := univ.biUnion blocks
  have hu : U ⊆ S := biUnion_subset.mpr (fun i _ => hs i)
  have hp : (0 : ℝ) < #S := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hsum : (#(U ∩ F) : ℝ) ≤ ∑ E ∈ S, (v E + ε) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun E _ _ => add_nonneg (hv E) hε))
    have hdis : (↑(univ : Finset T) : Set T).PairwiseDisjoint blocks := fun _ _ _ _ hij => hd hij
    have hdis' : (↑(univ : Finset T) : Set T).PairwiseDisjoint (fun i => blocks i ∩ F) :=
      fun _ _ _ _ hij => (hd hij).mono (inter_subset_left ..) (inter_subset_left ..)
    have hid : U ∩ F = univ.biUnion (fun i => blocks i ∩ F) := by
      ext E
      simp [U]
    rw [hid, card_biUnion hdis', Nat.cast_sum, sum_biUnion hdis]
    exact sum_le_sum (fun i _ => h i)
  have he : (#(F \ U) : ℝ) + #(U ∩ F) = #F := by
    rw [← Nat.cast_add, inter_comm, card_sdiff_add_card_inter]
  rw [mass, inter_eq_right.mpr hf, av, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  change (#(F \ U) : ℝ) ≤ _ at hbad
  linarith

namespace Prices

variable {b : CriticalExample}

def score (p : Prices b) (E : Edge) := rowScore b.coreSize b.t p.w p.r E

def probability (p : Prices b) (h : ℝ) :=
  av (slice b.n b.k) (fun E => success p.σ (p.score E + h))

/-- Both bounds use the same prices and the same error terms. -/
structure Covers (p : Prices b) (h e : ℝ) : Prop where
  total : mass (slice b.n b.k) b.F ≤ e + p.probability h
  low : ∀ a : ℝ, h - 1/2 < p.σ * a → p.low ≤ e + normalCDF a

theorem covers_of_groups (p : Prices b) (h : ℝ)
    (hs : ∀ i, blocks i ⊆ slice b.n b.k)
    (hd : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    (hbad : (#(b.F \ univ.biUnion blocks) : ℝ) ≤ δ * #(slice b.n b.k))
    (hε : 0 ≤ ε) (α : T → ℝ)
    (ha : ∀ i, (#(blocks i ∩ b.F) : ℝ) ≤ #(blocks i) * α i)
    (hb : ∀ i, ∀ E ∈ blocks i, α i ≤ success p.σ (p.score E + h) + ε) :
    p.Covers h (δ + ε) := by
  have hn : (slice b.n b.k).Nonempty := card_pos.mp (by
    rw [card_slice]; exact Nat.choose_pos (b.rank_le.trans b.core_le))
  constructor
  · apply count_grouped hn b.uniform hs hd hbad hε _ (fun _ => success_nonneg ..)
    intro i
    apply (ha i).trans
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun E he => hb i E he)
  · intro a hlo
    have hsub : b.lowRows p.w p.r ⊆ b.F := filter_subset ..
    have hbad' : (#(b.lowRows p.w p.r \ univ.biUnion blocks) : ℝ) ≤
        δ * #(slice b.n b.k) :=
      (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff hsub (Subset.refl _)))).trans hbad
    rw [← av_const hn (normalCDF a)]
    apply count_grouped hn (hsub.trans b.uniform) hs hd hbad' hε _
      (fun _ => measureReal_nonneg)
    intro i
    by_cases hne : (blocks i ∩ b.lowRows p.w p.r).Nonempty
    · obtain ⟨E, he, hl⟩ := show ∃ E, E ∈ blocks i ∧ E ∈ b.lowRows p.w p.r from
        hne.imp fun _ h => mem_inter.mp h
      have hh : p.score E < -(1/2) := (mem_filter.mp hl).2
      have hprob := success_upper p.normalized.gaussian_nonneg
        (by linarith : p.score E + h < p.σ * a)
      rw [sum_const, nsmul_eq_mul]
      apply (Nat.cast_le.mpr (card_le_card (inter_subset_inter_left hsub))).trans
      exact (ha i).trans (mul_le_mul_of_nonneg_left ((hb i E he).trans
        (add_le_add hprob le_rfl)) (Nat.cast_nonneg _))
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      exact sum_nonneg (fun _ _ => add_nonneg measureReal_nonneg hε)

theorem Covers.low_tendsto {b : ℕ → CriticalExample} {p : ∀ j, Prices (b j)} {h e : ℕ → ℝ}
    (hc : ∀ᶠ j in atTop, (p j).Covers (h j) (e j)) (hh : Tendsto h atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto (fun j => (p j).σ) atTop (𝓝 0)) :
    Tendsto (fun j => (p j).low) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun j => ha.trans_le (p j).low_nonneg
  intro c hpos
  let y := min (c / 2) (1/2)
  have hy : 0 < y := by unfold y; positivity
  have hy' : y < 1 := (min_le_right ..).trans_lt (by norm_num)
  have hyc : y < c := (min_le_left ..).trans_lt (by linarith)
  let a := normalQuantile y
  have hq : normalCDF a = y := normalCDF_quantile hy hy'
  have hlt : (0:ℝ) - 1/2 < 0 * a := by norm_num
  filter_upwards [hc, (hh.sub_const (1/2)).eventually_lt (hs.mul_const a) hlt,
    he.eventually_lt_const (sub_pos.mpr hyc)] with j hj hja hje
  exact (hj.low a hja).trans_lt (by linarith)

end Prices

end

end LargeKT
