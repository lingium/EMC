module

public import FixK.Rounding
public import Common.Prefix

/-!
# A finite grid for prefix capacities

Removing the first two grid intervals pays for both the rounding error
and the gap to the next grid point. For fixed rank this gives a sublinear
cost without concentration inequalities.
-/

@[expose] public section

open Finset LargeKT

namespace FixK

variable {n k t D d : ℕ} {F : Fin t → Family}

private def cut (k t d : ℕ) (q : Fin D) := min (k*t) (2*d + (q.val+1)*d)

private theorem cut_interval (hd : 0 < d) (hD : k*t ≤ D*d) {x : ℕ}
    (hx : 2*d ≤ x) (hx' : x < k*t) :
    ∃ q : Fin D, x ≤ cut k t d q ∧ cut k t d q ≤ x + d := by
  have hq : (x - 2*d) / d < D := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨_, hq⟩, ?_⟩
  simp only [cut, Nat.add_mul, Nat.one_mul]
  have := Nat.div_mul_le_self (x-2*d) d
  have := Nat.lt_div_mul_add (a := x-2*d) hd
  omega

private theorem mesh_allocation (hF : ∀ i, F i ⊆ slice n k) (hs : ∀ i, Shifted (F i))
    (hd : 0 < d) (hD : k*t ≤ D*d)
    (A : Fin t → Edge) (hA : ∀ i, A i ∈ F i)
    (havoid : ∀ i, Disjoint (A i) (range (2*d)))
    (hcap : ∀ q : Fin D, ∑ i, (#(A i ∩ range (cut k t d q)) : ℝ) ≤ (cut k t d q : ℝ) - d) :
    ∃ B : Fin t → Edge, (∀ i, B i ∈ F i) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) := by
  apply prefix_allocation_colored F hs A hA
  intro x
  by_cases h : x < k*t
  · by_cases hx : 2*d ≤ x
    · obtain ⟨q, hq, hq'⟩ := cut_interval hd hD hx h
      calc
        _ ≤ ∑ i, #(A i ∩ range (cut k t d q)) :=
          sum_le_sum fun i _ => card_le_card (inter_subset_inter_left (range_mono hq))
        _ ≤ x := by
          have hq'' : (cut k t d q : ℝ) ≤ x + (d : ℝ) := by exact_mod_cast hq'
          have hu := (hcap q).trans (sub_le_iff_le_add.mpr hq'')
          exact_mod_cast hu
    · have hempty (i : Fin t) : A i ∩ range x = ∅ :=
        disjoint_iff_inter_eq_empty.mp ((havoid i).mono_right (range_mono (by omega)))
      simp [hempty]
  · calc
      _ ≤ ∑ _ : Fin t, k := sum_le_sum fun i _ =>
        (card_le_card (inter_subset_left ..)).trans_eq (mem_slice.mp (hF i (hA i))).2
      _ = k * t := by simp [Nat.mul_comm]
      _ ≤ x := le_of_not_gt h

/-- A strict certificate on each joint selection avoiding the initial interval.
The prices are nonnegative and constant beyond the last cut, where they vanish. -/
theorem mesh_prices (hF : ∀ i, F i ⊆ slice n k) (hs : ∀ i, Shifted (F i))
    (hno : ¬ ∃ B : Fin t → Edge, (∀ i, B i ∈ F i) ∧ Pairwise (fun i j => Disjoint (B i) (B j)))
    (hd : 0 < d) (hD : k*t ≤ D*d) (hbuffer : 2*D*k ≤ d) (hstart : 2*d ≤ k*t) :
    ∃ p : ℕ → ℝ, Antitone p ∧ (∀ v, 0 ≤ p v) ∧ (∀ v, k*t ≤ v → p v = 0) ∧
      ∀ A : Fin t → Edge, (∀ i, A i ∈ F i) → (∀ i, Disjoint (A i) (range (2*d))) →
        (∑ v ∈ range n \ range (2*d), p v) < ∑ i, ∑ v ∈ A i, p v := by
  classical
  let G (i : Fin t) := (F i).filter fun E => Disjoint E (range (2*d))
  let x : Fin D → ℕ := cut k t d
  let a := fun (i : Fin t) (E : G i) (q : Fin D) => (#(E.val ∩ range (x q)) : ℝ)
  have ha (i : Fin t) (E : G i) (q : Fin D) : |a i E q| ≤ k := by
    rw [abs_of_nonneg (show 0 ≤ a i E q from Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr ((card_le_card (inter_subset_left ..)).trans_eq
      (mem_slice.mp (hF i (mem_filter.mp E.property).1)).2)
  obtain ⟨u, hu, hsep⟩ := joint_capacity_separation a (fun q => (x q : ℝ) - d)
    (Nat.cast_nonneg k) ha (by
      rintro ⟨f, hf⟩
      apply hno
      exact mesh_allocation hF hs hd hD (fun i => (f i).val)
        (fun i => (mem_filter.mp (f i).property).1)
        (fun i => (mem_filter.mp (f i).property).2) hf)
  have hx (q : Fin D) : 2*d ≤ x q := le_min hstart (Nat.le_add_right _ _)
  have hxp (v : ℕ) : 0 ≤ prefixPrice x u v := by
    exact sum_nonneg fun q _ => by split <;> simp [hu]
  refine ⟨prefixPrice x u, prefixPrice_antitone hu, hxp,
    fun _ hv => prefixPrice_eq_zero (fun _ => min_le_left ..) hv, ?_⟩
  intro A hA havoid
  let f : ∀ i, ↥(G i) := fun i => ⟨A i, mem_filter.mpr ⟨hA i, havoid i⟩⟩
  simp_rw [sum_prefixPrice x u]
  apply lt_of_le_of_lt _ (hsep f)
  refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (hu q)
  have hsub : (range n \ range (2*d)) ∩ range (x q) ⊆ range (x q) \ range (2*d) :=
    fun _ hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).2, (mem_sdiff.mp (mem_inter.mp hv).1).2⟩
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset (range_mono (hx q)), card_range, card_range] at hc
  have hle : (#((range n \ range (2*d)) ∩ range (x q)) : ℝ) ≤ x q - (2 : ℝ)*d := by
    simpa only [Nat.cast_sub (hx q), Nat.cast_mul, Nat.cast_two] using (Nat.cast_le (α := ℝ)).mpr hc
  have hr : (2 : ℝ) * D * k ≤ d := by exact_mod_cast hbuffer
  rw [Fintype.card_fin]
  linarith

end FixK
