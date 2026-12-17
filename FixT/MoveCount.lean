module

public import LargeKT.RankSampling
public import LargeKT.StarLift
public import Mathlib.Analysis.Real.Sqrt

/-!
# One exchange between two blocks of a uniform slice

A set E has |L ∖ E| |E ∩ R| choices of an exchange from R to L.
For each fixed pair the exchange has a unique inverse. The L¹ deviation of
both degree counts from the same reference value bounds the loss of density.
-/

@[expose] public section

open Finset LargeKT LargeKT.Bridge

namespace FixT

noncomputable section

variable {L R W : Edge} {G A : Family} {n k t u : ℕ}

private def choices (L R E : Edge) : ℝ := (#(L \ E) : ℝ) * #(E ∩ R)

private theorem choices_sum (L R : Edge) (G : Family) :
    ∑ E ∈ G, choices L R E =
      ∑ i ∈ L, ∑ j ∈ R, (#{E ∈ G | i ∉ E ∧ j ∈ E} : ℝ) := by
  have h (E : Edge) : choices L R E =
      ∑ i ∈ L, ∑ j ∈ R, if i ∉ E ∧ j ∈ E then (1 : ℝ) else 0 := by
    have he : L \ E = L.filter (fun i => i ∉ E) := by ext; simp
    unfold choices
    rw [he, inter_comm E R, ← filter_mem_eq_inter, ← sum_boole, sum_mul]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ E
    · simp [hi]
    · simp [hi, filter_mem_eq_inter]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  simp only [sum_boole]

private theorem choices_bound
    (hmove : ∀ E ∈ G, ∀ i ∈ L, ∀ j ∈ R, i ∉ E → j ∈ E →
      E.map (Equiv.swap j i).toEmbedding ∈ A) :
    ∑ E ∈ G, choices L R E ≤ ∑ E ∈ A, choices R L E := by
  rw [choices_sum, choices_sum, sum_comm (s := R)]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => Nat.cast_le.mpr ?_
  apply card_le_card_of_injOn (fun E : Edge => E.map (Equiv.swap j i).toEmbedding)
  · intro E he
    obtain ⟨he, hiE, hjE⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hmove E he i hi j hj hiE hjE, by simp [mem_map_equiv, hiE, hjE]⟩
  · intro E _ D _ he
    exact map_injective _ he

private theorem sum_fluct_abs (hk : 2 ≤ k) (hn : 2*k ≤ n) (hW : W ⊆ range n)
    (hg : G ⊆ slice n k) :
    ∑ E ∈ G, |fluct n W E| ≤ Real.sqrt #W * #(slice n k) := by
  let S := slice n k
  have hs : S.Nonempty := slice_nonempty (by rw [card_range]; omega)
  have hp : (0 : ℝ) < #S := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfrac : (k : ℝ) / n ≤ 1 :=
    (div_le_one hn').mpr (by exact_mod_cast (show k ≤ n by omega))
  have h := av_sq_le_sqMean hs (fun E => |fluct n W E|)
  simp only [sqMean, sq_abs] at h
  have hsq : (av S (fun E => |fluct n W E|))^2 ≤ #W :=
    h.trans ((fluct_second hk hn hW).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hfrac))
  have hab : av S (fun E => |fluct n W E|) ≤ Real.sqrt #W :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  exact (sum_le_sum_of_subset_of_nonneg hg (fun _ _ _ => abs_nonneg _)).trans
    ((div_le_iff₀ hp).mp hab)

private def typical (n k u : ℕ) : ℝ :=
  (u - (k : ℝ) / n * u) * ((k : ℝ) / n * u)

private theorem choices_error {E : Edge} (he : E ∈ slice n k) (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hl : #L = u) (hr : #R = u) :
    |choices L R E - typical n k u| ≤ (u : ℝ) * (|fluct n L E| + |fluct n R E|) := by
  let p := (k : ℝ) / n * u
  have hp : 0 ≤ p := by unfold p; positivity
  have hpu : p ≤ (u : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one (Nat.cast_pos.mpr (by omega : 0 < n))).mpr
      (by exact_mod_cast (show k ≤ n by omega)))
  have hR : (#(E ∩ R) : ℝ) ≤ u := Nat.cast_le.mpr ((card_le_card (inter_subset_right ..)).trans_eq hr)
  have hident : choices L R E - typical n k u =
      -(fluct n L E) * #(E ∩ R) + ((u : ℝ) - p) * fluct n R E := by
    have heq : L \ E = L \ (E ∩ L) := by ext; simp
    unfold choices typical fluct p
    rw [heq, card_sdiff_of_subset (inter_subset_right ..),
      Nat.cast_sub (card_le_card (inter_subset_right ..)), (mem_slice.mp he).2, hl, hr]
    ring
  rw [hident, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) #(E ∩ R)), mul_comm]
    exact mul_le_mul_of_nonneg_right hR (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hpu)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hp) (abs_nonneg _)

private theorem choices_mass_error (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hL : L ⊆ range n) (hR : R ⊆ range n) (hl : #L = u) (hr : #R = u)
    (hg : G ⊆ slice n k) :
    |(∑ E ∈ G, choices L R E) / (#(slice n k) : ℝ) -
      typical n k u * mass (slice n k) G| ≤ 2 * (u : ℝ) * Real.sqrt u := by
  have hp : (0 : ℝ) < #(slice n k) :=
    Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty (by rw [card_range]; omega)))
  have hsL := sum_fluct_abs hk hn hL hg
  have hsR := sum_fluct_abs hk hn hR hg
  rw [hl] at hsL
  rw [hr] at hsR
  rw [mass, inter_eq_right.mpr hg, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hp,
    div_le_iff₀ hp, mul_comm (typical n k u), ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun E he => choices_error (hg he) hk hn hl hr)).trans ?_)
  rw [← mul_sum, sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add hsL hsR) (Nat.cast_nonneg u)).trans_eq ?_
  ring

private theorem typical_lower (hk : 2 ≤ k) (hn : 2*k ≤ n) (ht : n ≤ 2*t*k) (u : ℕ) :
    (u : ℝ)^2 ≤ 4*t*typical n k u := by
  let p := (k : ℝ) / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : 2*p ≤ 1 := by
    unfold p
    rw [← mul_div_assoc, div_le_one hn']
    exact_mod_cast hn
  have h2 : 1 ≤ 2*t*p := by
    unfold p
    rw [← mul_div_assoc, le_div_iff₀ hn', one_mul]
    exact_mod_cast ht
  have h3 : 1 ≤ 4*t*((1-p)*p) := by
    linarith only [h2, mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*t*p by positivity)]
  change _ ≤ 4*t*((u - p*u)*(p*u))
  linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg (u : ℝ))]

/-- Moving one occupied site in R to a vacant site in L loses at most
16 t / √u in density. The target family may include other sets as well. -/
theorem move_step_mass (hk : 2 ≤ k) (hn : 2*k ≤ n) (ht : n ≤ 2*t*k)
    (hu : 0 < u) (hL : L ⊆ range n) (hR : R ⊆ range n) (hl : #L = u) (hr : #R = u)
    (hg : G ⊆ slice n k) (ha : A ⊆ slice n k)
    (hmove : ∀ E ∈ G, ∀ i ∈ L, ∀ j ∈ R, i ∉ E → j ∈ E →
      E.map (Equiv.swap j i).toEmbedding ∈ A) :
    mass (slice n k) G ≤ mass (slice n k) A + 16 * (t : ℝ) / Real.sqrt u := by
  let S := slice n k
  have h₁ := (abs_le.mp (choices_mass_error hk hn hL hR hl hr hg)).1
  have h₂ := (abs_le.mp (choices_mass_error hk hn hR hL hr hl ha)).2
  have h₃ := div_le_div_of_nonneg_right (choices_bound hmove) (Nat.cast_nonneg (α := ℝ) #S)
  have he : typical n k u * (mass S G - mass S A) ≤ 4 * (u : ℝ) * Real.sqrt u := by
    unfold S at *
    linarith only [h₁, h₂, h₃]
  have hup : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  rw [← sub_le_iff_le_add']
  by_cases h : mass S G - mass S A ≤ 0
  · exact h.trans (by positivity)
  have hs : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos_of_pos hup
  have hh := mul_le_mul_of_nonneg_right (typical_lower hk hn ht u) (le_of_not_ge h)
  have hfinal : (u : ℝ)^2 * (mass S G - mass S A) ≤ 16 * t * (u : ℝ) * Real.sqrt u := by
    linarith only [hh, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) t)]
  apply (le_div_iff₀ hs).mpr
  apply le_of_mul_le_mul_right _ (mul_pos hup hs)
  calc
    _ = (u : ℝ)^2 * (mass S G - mass S A) := by
      rw [show ∀ a : ℝ, a * Real.sqrt u * (u * Real.sqrt u) = (u : ℝ) * Real.sqrt u ^ 2 * a
        from fun _ => by ring, Real.sq_sqrt hup.le, sq]
    _ ≤ _ := hfinal.trans_eq (mul_assoc ..)

end
end FixT
