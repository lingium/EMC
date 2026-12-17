module

public import FixT.MaximalPair

/-!
# Maximal inequality on a slice

Stop at the first violation along a nested sequence of subsets. Up to half
the ground, the conditional terminal count retains at least half the past
centred count. Completion of a square then bounds the sum of the stopping
costs by four times the terminal second moment.
-/

@[expose] public section

open Finset LargeKT LargeKT.Bridge

namespace FixT

noncomputable section

variable {n l b j : ℕ} {U V : Edge} {W : ℕ → Edge} {u : ℝ}

/-- A nonnegative weight depending only on U may be used to compare the
second moments at U and V. -/
theorem fluct_second_compare (hn : 0 < n) (hu : U ⊆ V) (hv : V ⊆ range n)
    (hb : 2*#V ≤ n) (w : Edge → ℝ) (hw : ∀ E, 0 ≤ w E)
    (hw' : ∀ A ∈ slice n l, ∀ B ∈ slice n l, A ∩ U = B ∩ U → w A = w B) :
    ∑ E ∈ slice n l, w E * (fluct n U E)^2 ≤
      4 * (∑ E ∈ slice n l, w E * (fluct n V E)^2) := by
  let f := fun E => w E * fluct n U E
  have hf : ∀ A ∈ slice n l, ∀ B ∈ slice n l, A ∩ U = B ∩ U → f A = f B := by
    intro A ha B hb h
    unfold f fluct
    rw [hw' A ha B hb h, h, (mem_slice.mp ha).2, (mem_slice.mp hb).2]
  have hpair := fluct_pairing hn hu hv hf
  let a := (n : ℝ) - #U
  let c := (n : ℝ) - #V
  have ha : 0 < a := sub_pos.mpr (by
    have := card_le_card hu
    exact_mod_cast (show #U < n by omega))
  have hac : a ≤ 2 * c := by
    have hb' : 2 * (#V : ℝ) ≤ n := by exact_mod_cast hb
    unfold a c
    linarith [Nat.cast_nonneg (α := ℝ) #U]
  let X := ∑ E ∈ slice n l, w E * (fluct n U E)^2
  let Y := ∑ E ∈ slice n l, w E * (fluct n V E)^2
  let Z := ∑ E ∈ slice n l, f E * fluct n V E
  have hX : 0 ≤ X := sum_nonneg fun E _ => mul_nonneg (hw E) (sq_nonneg _)
  have hZ : a * Z = c * X := by
    unfold a Z c X
    rw [hpair]
    congr 1
    exact sum_congr rfl fun E _ => by unfold f; ring
  have hXZ : X ≤ 2 * Z := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hZ, mul_le_mul_of_nonneg_right hac hX]
  have hsq : 4 * Z ≤ X + 4 * Y := by
    unfold Z X Y
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro E _
    unfold f
    linarith only [mul_nonneg (hw E) (sq_nonneg (fluct n U E - 2 * fluct n V E))]
  exact show X ≤ 4 * Y by linarith only [hXZ, hsq]

private def hit (n : ℕ) (W : ℕ → Edge) (u : ℝ) (E : Edge) (j : ℕ) : Prop :=
  u < |fluct n (W j) E| ∧ ∀ i < j, |fluct n (W i) E| ≤ u

private theorem sum_hit (n b : ℕ) (W : ℕ → Edge) (u : ℝ) (E : Edge) :
    (∑ j ∈ range (b+1), flag (hit n W u E j)) =
      flag (∃ i ≤ b, u < |fluct n (W i) E|) := by
  classical
  by_cases h : ∃ i ≤ b, u < |fluct n (W i) E|
  · let j := Nat.find h
    obtain ⟨hj, hj'⟩ : j ≤ b ∧ u < |fluct n (W j) E| := Nat.find_spec h
    have hf : hit n W u E j := ⟨hj', fun _ hi =>
      le_of_not_gt fun hlt => Nat.find_min h hi ⟨hi.le.trans hj, hlt⟩⟩
    rw [flag_of _ h, sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj)), flag_of _ hf]
    intro i _ hne
    apply flag_not
    intro hi
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hi.1.not_ge (hf.2 i hlt)
    · exact hj'.not_ge (hi.2 j hlt)
  · rw [flag_not _ h]
    exact sum_eq_zero fun i hi => flag_not _ fun hf =>
      h ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), hf.1⟩

private theorem hit_stopped (hn : 0 < n) (hu : 0 ≤ u) (hm : Monotone W)
    (hw : W b ⊆ range n) (hb : 2*#(W b) ≤ n) (hj : j ≤ b) (l : ℕ) :
    u^2 * (∑ E ∈ slice n l, flag (hit n W u E j)) ≤
      4 * (∑ E ∈ slice n l, flag (hit n W u E j) * (fluct n (W b) E)^2) := by
  let w := fun E => flag (hit n W u E j)
  have hw' : ∀ A ∈ slice n l, ∀ B ∈ slice n l, A ∩ W j = B ∩ W j → w A = w B := by
    intro A ha B hB he
    have hf (i : ℕ) (hi : i ≤ j) : fluct n (W i) A = fluct n (W i) B := by
      have he' := congrArg (fun T : Edge => T ∩ W i) he
      simp only [inter_assoc, inter_eq_right.mpr (hm hi)] at he'
      rw [fluct, fluct, he', (mem_slice.mp ha).2, (mem_slice.mp hB).2]
    unfold w
    congr 1
    unfold hit
    rw [hf j le_rfl]
    exact propext (and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' fun hi => by rw [hf i hi.le])
  refine le_trans ?_ (fluct_second_compare hn (hm hj) hw hb w (fun _ => flag_nonneg _) hw')
  rw [mul_sum]
  apply sum_le_sum
  intro E _
  by_cases h : hit n W u E j
  · unfold w
    rw [flag_of _ h, mul_one, one_mul]
    simpa only [sq_abs] using pow_le_pow_left₀ hu h.1.le 2
  · unfold w
    rw [flag_not _ h, mul_zero, zero_mul]

private theorem slice_maximal_second (hn : 0 < n) (hu : 0 ≤ u) (hm : Monotone W)
    (hw : W b ⊆ range n) (hb : 2*#(W b) ≤ n) (l : ℕ) :
    u^2 * av (slice n l) (fun E => flag (∃ i ≤ b, u < |fluct n (W i) E|)) ≤
      4 * sqMean (slice n l) (fluct n (W b)) := by
  rw [sqMean, av, av, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp_rw [← sum_hit]
  rw [sum_comm, mul_sum]
  apply (sum_le_sum fun j hj =>
    hit_stopped hn hu hm hw hb (Nat.le_of_lt_succ (mem_range.mp hj)) l).trans
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun E _ => ?_
  rw [← sum_mul, sum_hit]
  exact mul_le_of_le_one_left (sq_nonneg _) (flag_le_one _)

/-- Uniform maximal inequality for a chain contained in half the ground.
It applies to forward prefixes and to prefixes taken in reverse order. -/
theorem slice_maximal (hn : 0 < n) (hl : 2*l ≤ n) (hu : 1 ≤ u) (hm : Monotone W)
    (hw : W b ⊆ range n) (hb : 2*#(W b) ≤ n) :
    av (slice n l) (fun E => flag (∃ i ≤ b, u < |fluct n (W i) E|)) ≤
      4 * ((l : ℝ) / n * #(W b)) / u^2 := by
  have hu' : 0 < u := by linarith
  by_cases h : 2 ≤ l
  · rw [le_div_iff₀ (sq_pos_of_pos hu'), mul_comm]
    exact (slice_maximal_second hn hu'.le hm hw hb l).trans
      (mul_le_mul_of_nonneg_left (fluct_second h hl hw) (by norm_num))
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he (E : Edge) (hE : E ∈ slice n l) :
      flag (∃ i ≤ b, u < |fluct n (W i) E|) = 0 := by
    apply flag_not
    rintro ⟨i, hi, huE⟩
    have h₁ : (#(E ∩ W i) : ℝ) ≤ #E := Nat.cast_le.mpr (card_le_card (inter_subset_left ..))
    have h₂ : (#(W i) : ℝ) ≤ n := Nat.cast_le.mpr
      ((card_le_card ((hm hi).trans hw)).trans_eq (card_range _))
    have h₃ : (#E : ℝ) / n * #(W i) ≤ #E :=
      (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (#E : ℝ) / n)).trans_eq
        (div_mul_cancel₀ _ hp.ne')
    have h₄ : (#E : ℝ) ≤ 1 := by
      rw [(mem_slice.mp hE).2]
      exact_mod_cast (show l ≤ 1 by omega)
    apply huE.not_ge
    rw [fluct, abs_le]
    constructor <;> linarith only [hu, h₁, h₃, h₄, Nat.cast_nonneg (α := ℝ) #(E ∩ W i),
      show 0 ≤ (#E : ℝ) / n * #(W i) by positivity]
  rw [av, sum_eq_zero he, zero_div]
  positivity

end
end FixT
