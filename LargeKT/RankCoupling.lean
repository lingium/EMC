module

public import LargeKT.RankSampling
public import Common.Greedy

/-! Coupling a fixed rank to a random rank. The change is a single
uniform difference block under the shared permutation. -/

@[expose] public section

open Finset

namespace LargeKT.Bridge

noncomputable section

variable {m d r : ℕ} {W : Edge} {u : ℝ}

theorem meanPerm_le {f g : Perm m → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    meanPerm m f ≤ meanPerm m g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem meanPerm_add (m : ℕ) (f g : Perm m → ℝ) :
    meanPerm m (fun σ => f σ + g σ) = meanPerm m f + meanPerm m g := by
  rw [meanPerm, meanPerm, meanPerm, sum_add_distrib, add_div]

theorem meanPerm_sum {ι : Type} [Fintype ι] (m : ℕ) (f : ι → Perm m → ℝ) :
    meanPerm m (fun σ => ∑ i, f i σ) = ∑ i, meanPerm m (f i) := by
  unfold meanPerm
  rw [sum_comm, Finset.sum_div]

private theorem one_rank_error (A : Finset (Fin m)) (hA : #A = d)
    (hm : 2*d ≤ m) (hw : W ⊆ range m) (hu : 1 ≤ u) :
    meanPerm m (fun σ => flag (u < |fluct m W (takeSet σ A)|)) ≤
      (d : ℝ) / m * #W / u^2 := by
  rw [perm_mean A hA (fun E => flag (u < |fluct m W E|))]
  by_cases hd : 2 ≤ d
  · rw [le_div_iff₀ (by positivity), mul_comm, ← av_smul]
    apply le_trans _ (fluct_second hd hm hw)
    apply av_mono
    intro E _
    by_cases h : u < |fluct m W E|
    · rw [flag_of _ h, mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ (by linarith : 0 ≤ u) h.le 2
    · rw [flag_not _ h, mul_zero]
      exact sq_nonneg _
  · have he : av (slice m d) (fun E => flag (u < |fluct m W E|)) = av (slice m d) (fun _ => 0) := by
      apply av_congr
      intro E he
      apply flag_not
      apply not_lt.mpr
      have h1 : #(E ∩ W) ≤ #E := card_le_card (inter_subset_left ..)
      have h2 : #W ≤ m := (card_le_card hw).trans_eq (card_range m)
      have h3 := (mem_slice.mp he).2
      have hx : (#E : ℝ) ≤ 1 := by exact_mod_cast (show #E ≤ 1 by omega)
      have h4 : (#E:ℝ) / m * #W ≤ #E := by
        apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h2) (by positivity : 0 ≤ (#E:ℝ) / m)).trans
        by_cases h : m = 0
        · simp [h]
        · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)]
      rw [fluct, abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) #(E ∩ W), Nat.cast_le (α := ℝ) |>.mpr h1,
        show 0 ≤ (#E:ℝ) / m * #W by positivity]
    rw [he]
    simp only [av, sum_const_zero, zero_div]
    positivity

def sample {m : ℕ} (σ : Perm m) (r : ℕ) := takeSet σ (init m r)

theorem sample_mem (σ : Perm m) (hr : r ≤ m) : sample σ r ∈ slice m r :=
  mem_slice.mpr ⟨takeSet_subset .., (takeSet_card ..).trans (init_card hr)⟩

private theorem nested_error (hr : r ≤ m) (hdr : d ≤ r) (hm : 2*r ≤ m)
    (hw : W ⊆ range m) (hu : 1 ≤ u) :
    meanPerm m (fun σ => flag (u < |fluct m W (sample σ r) - fluct m W (sample σ d)|)) ≤
      (↑(r-d : ℕ) : ℝ) / m * #W / u^2 := by
  have hsub : init m d ⊆ init m r := fun _ h =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.trans_le hdr⟩
  have hA : #(init m r \ init m d) = r-d := by
    rw [card_sdiff_of_subset hsub, init_card hr, init_card (hdr.trans hr)]
  have hl := one_rank_error _ hA (by omega) hw hu
  simp_rw [takeSet_sdiff, fluct_sdiff (takeSet_mono _ hdr)] at hl
  exact hl

theorem rank_error (hr : 2*r ≤ m) (hd : 2*d ≤ m) (hw : W ⊆ range m)
    (hu : 1 ≤ u) {B : ℝ} (hb : |(r:ℝ) - d| ≤ B) :
    meanPerm m (fun σ => flag (u < |fluct m W (sample σ r) - fluct m W (sample σ d)|)) ≤
      B / m * #W / u^2 := by
  have hbound (x : ℝ) (h : x ≤ B) : x / m * #W / u^2 ≤ B / m * #W / u^2 := by gcongr
  rcases le_total d r with h | h
  · apply (nested_error (by omega) h hr hw hu).trans
    apply hbound
    rw [Nat.cast_sub h]
    exact (le_abs_self _).trans hb
  · simp_rw [abs_sub_comm (fluct m W (sample _ r))]
    apply (nested_error (by omega) h hd hw hu).trans
    apply hbound
    rw [Nat.cast_sub h, ← neg_sub]
    exact (neg_le_abs _).trans hb

variable {ι : Type} [Fintype ι]

def rankOK (m r : ℕ) (F : Family) (J : ι → Edge) (u : ι → ℝ) (B : ℝ) (E : Edge) : Prop :=
  ∃ A ∈ slice m r ∩ F, (A ⊆ E ∨ E ⊆ A) ∧ |(r:ℝ) - #E| ≤ B ∧
    ∀ i, |fluct m (J i) A - fluct m (J i) E| ≤ u i

theorem rank_mass (hr : 2*r ≤ m) (hd : 2*d ≤ m)
    (F : Family) (J : ι → Edge) (u : ι → ℝ) (hw : ∀ i, J i ⊆ range m)
    (hu : ∀ i, 1 ≤ u i) {B : ℝ} (hb : |(r:ℝ) - d| ≤ B) :
    mass (slice m r) F ≤ av (slice m d) (fun E => flag (rankOK m r F J u B E)) +
      ∑ i, B / m * #(J i) / (u i)^2 := by
  classical
  let bad i := fun σ : Perm m =>
    flag (u i < |fluct m (J i) (sample σ r) - fluct m (J i) (sample σ d)|)
  have hsum : meanPerm m (fun σ => ∑ i, bad i σ) ≤ ∑ i, B / m * #(J i) / (u i)^2 := by
    rw [meanPerm_sum]
    exact sum_le_sum fun i _ => rank_error hr hd (hw i) (hu i) hb
  have hr' := init_card (show r ≤ m by omega)
  have hd' := init_card (show d ≤ m by omega)
  rw [← av_indicator, ← perm_mean _ hr', ← perm_mean _ hd']
  apply le_trans _ (add_le_add le_rfl hsum)
  rw [← meanPerm_add]
  apply meanPerm_le
  intro σ
  have hp : 0 ≤ ∑ i, bad i σ := sum_nonneg fun _ _ => flag_nonneg _
  change (if sample σ r ∈ F then 1 else 0) ≤ flag (rankOK m r F J u B (sample σ d)) + _
  have hv := flag_nonneg (rankOK m r F J u B (sample σ d))
  split
  · rename_i hsr
    by_cases hn : ∀ i, |fluct m (J i) (sample σ r) - fluct m (J i) (sample σ d)| ≤ u i
    · have hOK : rankOK m r F J u B (sample σ d) := by
        refine ⟨sample σ r, mem_inter.mpr ⟨sample_mem σ (by omega), hsr⟩,
          (le_total r d).imp (takeSet_mono σ) (takeSet_mono σ), ?_, hn⟩
        rwa [(mem_slice.mp (sample_mem σ (by omega : d ≤ m))).2]
      rwa [flag_of _ hOK, le_add_iff_nonneg_right]
    · push Not at hn
      obtain ⟨i, hi⟩ := hn
      have hi' : bad i σ = 1 := flag_of _ hi
      exact le_add_of_nonneg_of_le hv (hi'.ge.trans
        (single_le_sum (f := fun j => bad j σ) (fun _ _ => flag_nonneg _) (mem_univ i)))
  · exact add_nonneg hv hp

theorem bern_by_rank (U : Edge) (p : ℝ) (f : Edge → ℝ) :
    bern p U f = ∑ d ∈ range (#U+1), binWeight #U p d * av (U.powersetCard d) f := by
  unfold bern
  have hall : ∀ E ∈ U.powerset, #E ∈ range (#U + 1) :=
    fun _ he => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp he)))
  rw [← sum_fiberwise_of_maps_to (g := card) hall]
  apply sum_congr rfl
  intro d hd
  have hdp : (0 : ℝ) < (#U).choose d :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hd)))
  have he : {E ∈ U.powerset | #E = d} = U.powersetCard d := by ext; simp
  rw [he, binWeight, av, card_powersetCard, show
    ((#U).choose d : ℝ)*p^d*(1-p)^(#U-d) * ((∑ E ∈ U.powersetCard d, f E) / (#U).choose d) =
    (p^d * (1-p)^(#U-d)) * ∑ E ∈ U.powersetCard d, f E by field_simp, mul_sum]
  apply sum_congr rfl
  intro E he
  rw [weight, (mem_powersetCard.mp he).2]

/-- Average the nested-sample comparison over the binomial rank. -/
theorem rank_transfer {k : ℕ} {B : ℝ} (hk : 0 < k) (hkm : 4*k ≤ m)
    (hr : r ≤ k) (hb : 0 < B) (hbk : B ≤ k) (hgap : (↑(k-r : ℕ) : ℝ) ≤ B/2)
    (F : Family) (J : ι → Edge) (u : ι → ℝ) (hw : ∀ i, J i ⊆ range m)
    (hu : ∀ i, 1 ≤ u i) :
    mass (slice m r) F ≤ bern (k / (m:ℝ)) (range m) (fun E => flag (rankOK m r F J u B E)) +
      4 * k / B^2 + ∑ i, B / m * #(J i) / (u i)^2 := by
  let p : ℝ := k / (m:ℝ)
  let C := ∑ i, B / m * #(J i) / (u i)^2
  let f := fun E => flag (rankOK m r F J u B E)
  let g := fun d : ℕ => (4 / B^2) * ((d:ℝ)-k)^2
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast (show k ≤ m by omega))
  have he : (#(range m):ℝ) * p = k := by rw [card_range]; exact mul_div_cancel₀ _ hm.ne'
  have hvar : bern p (range m) (fun E => g #E) ≤ 4 * k / B^2 := by
    have hh := bern_variance p (range m)
    unfold centeredCount at hh
    rw [he] at hh
    unfold g
    rw [bern_mul, hh]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg k)
      (sub_le_self (1:ℝ) hp)) (by positivity : 0 ≤ 4 / B^2)).trans_eq (by ring)
  have hineq (d : ℕ) : mass (slice m r) F ≤ av (slice m d) f + g d + C := by
    by_cases h : |(d:ℝ) - k| ≤ B/2
    · have hdb := (abs_le.mp h).2
      have hdm : (d : ℝ) ≤ 2 * k := by linarith
      have hd : d ≤ 2*k := by exact_mod_cast hdm
      have hdr : |(r:ℝ)-d| ≤ B := by
        rw [Nat.cast_sub hr] at hgap
        rw [abs_le]
        constructor <;> linarith [abs_le.mp h, show (r:ℝ) ≤ k by exact_mod_cast hr]
      apply (rank_mass (by omega : 2*r ≤ m) (by omega : 2*d ≤ m) F J u hw hu hdr).trans
      exact add_le_add (le_add_of_nonneg_right (by unfold g; positivity)) le_rfl
    · have hg : 1 ≤ g d := by
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ B/2) (le_of_not_ge h) 2
        rw [sq_abs] at hsq
        unfold g
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have hav : 0 ≤ av (slice m d) f :=
        div_nonneg (sum_nonneg (fun _ _ => flag_nonneg _)) (Nat.cast_nonneg _)
      have hC : 0 ≤ C := sum_nonneg fun _ _ => by positivity
      exact (mass_le_one ..).trans (by linarith)
  have hsum : bern p (range m) (fun _ => mass (slice m r) F) ≤
      bern p (range m) f + bern p (range m) (fun E => g #E) + bern p (range m) (fun _ => C) := by
    rw [bern_card p _ (fun _ => mass (slice m r) F), bern_by_rank, bern_card,
      bern_card p _ (fun _ => C), ← sum_add_distrib, ← sum_add_distrib, card_range]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left (hineq d)
    unfold binWeight
    have := sub_nonneg.mpr hp'
    positivity
  rw [bern_const, bern_const] at hsum
  exact hsum.trans (add_le_add (add_le_add le_rfl hvar) le_rfl)

end

end LargeKT.Bridge
