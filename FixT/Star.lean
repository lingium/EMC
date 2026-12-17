module

public import FixT.StarVariance

/-!
# Exact star bound at fixed matching number

Condition the tail edge on containing a point of at least average degree.
After deletion of that point, the tail and all missing links have the same
rank. The denominator for each missing link is exactly the size of a point
slice in the original tail. This removes the need to compare the spectra
of two different ranks.
-/

@[expose] public section

open Finset LargeKT

namespace FixT

noncomputable section

variable {k t d n : ℕ} {V H Q : Edge} {F : Family}

private theorem large_point (hk : 2 ≤ k) (hV : 2 * k ≤ #V) (F : Family) :
    ∃ u ∈ V, mass (V.powersetCard k) F ≤ pointDensity V k F u := by
  by_contra! h
  have hneg : ∑ i ∈ V, linearCoeff V k F i < ∑ _i ∈ V, (0 : ℝ) := by
    have h₁ : (1 : ℝ) < #V := by exact_mod_cast (show 1 < #V by omega)
    have h₂ : (k : ℝ) < #V := by exact_mod_cast (show k < #V by omega)
    exact sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun i hi =>
      mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (sub_neg.mpr (h i hi))
  rw [sum_linearCoeff hk hV F, sum_const_zero] at hneg
  exact lt_irrefl _ hneg

/-- Delete the conditioned point to identify its link with a uniform slice. -/
private theorem point_link {u : ℕ} (hu : u ∈ V) (hk : 1 ≤ k) (F : Family) :
    pointDensity V k F u =
      av ((V.erase u).powersetCard (k-1)) (fun B => if insert u B ∈ F then 1 else 0) := by
  rw [pointDensity, ← av_indicator, av, av, pointSlice_card hk hu,
    card_powersetCard, card_erase_of_mem hu]
  congr 1
  refine sum_bij' (fun E _ => E.erase u) (fun B _ => insert u B) ?_ ?_ ?_ ?_ ?_
  · intro E he
    obtain ⟨he, huE⟩ := mem_filter.mp he
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨erase_subset_erase u hsub, by rw [card_erase_of_mem huE, hc]⟩
  · intro B hb
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hb
    have hnot : u ∉ B := fun h => notMem_erase _ _ (hsub h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hu (hsub.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hnot, hc, Nat.sub_add_cancel hk]⟩, mem_insert_self ..⟩
  · exact fun E he => insert_erase (mem_filter.mp he).2
  · exact fun B hb => erase_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp hb).1 h))
  · intro E he
    rw [insert_erase (mem_filter.mp he).2]

/-- The total density of missing links on the smaller ground is bounded by
the original deficit divided by the size of one point slice. -/
private theorem link_budget {u : ℕ} (hu : u ∈ V) (hk : 1 ≤ k)
    (hV : k ≤ #V) (hmax : #V ≤ k*t)
    (hdef : deficit V H k F < #(V.powersetCard k ∩ F)) :
    (∑ i : H, mass ((V.erase u).powersetCard (k-1)) (missingLink V k F i)) <
      (t : ℝ) * mass (V.powersetCard k) F := by
  let A := (V.erase u).powersetCard (k-1)
  let B := V.powersetCard k
  have hA : (0 : ℝ) < #A := Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty
    (by rw [card_erase_of_mem hu]; omega)))
  have hB : (0 : ℝ) < #B := Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty hV))
  have hr : #B ≤ t * #A := by
    have he := Nat.add_one_mul_choose_eq (#V - 1) (k-1)
    rw [Nat.sub_add_cancel (hk.trans hV), Nat.sub_add_cancel hk] at he
    unfold A B
    rw [card_powersetCard, card_powersetCard, card_erase_of_mem hu]
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.mul_comm k ((#V).choose k), ← he, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hmax
  have hnum : (∑ i : H, (#(A ∩ missingLink V k F i) : ℝ)) < #(B ∩ F) := by
    have hdef' : (deficit V H k F : ℝ) < #(B ∩ F) := Nat.cast_lt.mpr hdef
    apply lt_of_le_of_lt _ hdef'
    rw [deficit, Nat.cast_sum]
    exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card (inter_subset_right ..))
  unfold mass
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_div_iff₀ hA hB]
  exact (mul_lt_mul_of_pos_right hnum hB).trans_le
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hr : (#B : ℝ) ≤ t * (#A : ℝ))
      (Nat.cast_nonneg #(B ∩ F))).trans_eq (by ring))

private theorem square_sum {ι : Type} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i)^2 ≤ Fintype.card ι * ∑ i, (f i)^2 := by
  have h (i j : ι) : 2 * (f i * f j) ≤ (f i)^2 + (f j)^2 := by
    linarith only [sq_nonneg (f i - f j)]
  have hs := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at hs
  linarith only [hs]

private theorem blocking_second {ι : Type} [Fintype ι] (hi : Fintype.card ι = d)
    (I : Edge → ℝ) (D : ι → Family)
    (hblock : ∀ E ∈ Q.powersetCard k, I E ≤ (∑ i, mass ((Q \ E).powersetCard k) (D i))^2)
    (hsecond : ∀ i, (d : ℝ)^4 * av (Q.powersetCard k)
      (fun E => mass ((Q \ E).powersetCard k) (D i) ^ 2) ≤
      6/5 * mass (Q.powersetCard k) (D i)) :
    (d : ℝ)^4 * av (Q.powersetCard k) I ≤
      d * (6/5 * ∑ i, mass (Q.powersetCard k) (D i)) := by
  let S := Q.powersetCard k
  let M := fun (E : Edge) (i : ι) => mass ((Q \ E).powersetCard k) (D i)
  have h₁ : av S I ≤ av S (fun E => d * ∑ i, (M E i)^2) := by
    apply av_mono
    intro E he
    have h := square_sum (M E)
    rw [hi] at h
    exact (hblock E he).trans h
  have h₂ : av S (fun E => ∑ i, (M E i)^2) = ∑ i, av S (fun E => (M E i)^2) := by
    unfold av
    rw [sum_comm]
    simp only [div_eq_mul_inv, sum_mul]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (d : ℝ)^4)).trans
  rw [av_smul, h₂, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun i _ => hsecond i

private theorem no_small_blocking {β γ : ℝ} (hd : 2 ≤ d) (ht : t = d+1)
    (hβ : 0 ≤ β) (hγ : γ < t * β)
    (h : (d : ℝ)^4 * β ≤ d * (6/5 * γ)) : False := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht' : (t : ℝ) = d + 1 := by exact_mod_cast ht
  have hc : (6/5 : ℝ) * t ≤ (d : ℝ)^3 := by
    have hsq : (4 : ℝ) ≤ (d : ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) d)]
  have hlt : (6/5 : ℝ) * γ < (d : ℝ)^3 * β := by
    linarith [mul_le_mul_of_nonneg_right hc hβ]
  exact h.not_gt (by linarith only [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < d)])

/-- A small family of tail edges cannot compensate for the missing links.
The centre can be any prescribed set of the appropriate size. -/
theorem small_star_on (t : ℕ) (ht : 3 ≤ t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k n : ℕ, 3 ≤ k → k*t ≤ n → n ≤ k*t + t - 1 →
      ∀ H : Edge, H ⊆ range n → #H = t-1 →
      ∀ F : Family, F ⊆ slice n k → ¬ HasMatching F t →
        mass ((range n \ H).powersetCard k) F ≤ ε → #F ≤ star n k t := by
  obtain ⟨η, hη, hsecond⟩ := sparse_kernel_second (t-1) (2*t) (by omega) (by omega)
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  refine ⟨η / t, by positivity, ?_⟩
  intro k n hk hn hu H hH hh F hf hfree hsmall
  by_contra! hex
  let V := range n \ H
  have hv : #V = n - (t - 1) := by rw [show #V = n - #H from tail_ground_card hH, hh]
  have hl : (k - 1)*t + 1 ≤ #V := by
    have := Nat.le_mul_of_pos_left t (show 0 < k by omega)
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hmin : 2*k ≤ #V := by
    have := Nat.mul_le_mul_left (k-1) ht
    omega
  have hmax : #V ≤ k*t := by omega
  obtain ⟨u, hU, hpoint⟩ := large_point (by omega) hmin F
  let Q := V.erase u
  let D := fun i : H => missingLink V k F i
  let β := mass (V.powersetCard k) F
  let γ := ∑ i, mass (Q.powersetCard (k-1)) (D i)
  have hγ : γ < (t : ℝ) * β :=
    link_budget hU (by omega) (by omega) hmax (strict_star_budget (by omega) hf hH hh hex)
  have hγ' : γ ≤ η := hγ.le.trans (by rw [mul_comm]; exact (le_div_iff₀ ht').mp hsmall)
  have hq : #Q = #V - 1 := card_erase_of_mem hU
  have hsize : (t-1) * (k-1) ≤ #Q - (k-1) := by
    rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
    omega
  have hbound : #Q ≤ (2*t) * (k-1) := by
    have h : k*t ≤ 2*(k-1)*t := Nat.mul_le_mul_right t (by omega)
    rw [Nat.mul_right_comm 2 t]
    omega
  have hD (i : H) : mass (Q.powersetCard (k-1)) (D i) ≤ η :=
    (single_le_sum (s := univ) (f := fun j => mass (Q.powersetCard (k-1)) (D j))
      (fun _ _ => mass_nonneg _ _) (mem_univ i)).trans hγ'
  let I := fun B : Edge => if insert u B ∈ F then (1 : ℝ) else 0
  have hblock (B : Edge) (hb : B ∈ Q.powersetCard (k-1)) :
      I B ≤ (∑ i, mass ((Q \ B).powersetCard (k-1)) (D i))^2 := by
    by_cases h : insert u B ∈ F
    · rw [show I B = 1 from ite_eq_left h]
      have hs := (mem_powersetCard.mp hb).1
      have he : insert u B ∈ V.powersetCard k := by
        refine mem_powersetCard.mpr ⟨insert_subset hU (hs.trans (erase_subset ..)), ?_⟩
        rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hs h)), (mem_powersetCard.mp hb).2]
        omega
      have hid : Q \ B = V \ insert u B := by ext x; simp [Q]; tauto
      rw [hid]
      exact one_le_pow₀ (missing_links_given_tail (by omega) hn hfree hh hH he h)
    · rw [show I B = 0 from ite_eq_right h]
      exact sq_nonneg _
  have h := blocking_second (d := t-1) (by rw [Fintype.card_coe, hh]) I D hblock
    (fun i => hsecond Q (k-1) (by omega) hsize hbound (D i) (hD i))
  rw [point_link hU (by omega) F] at hpoint
  exact no_small_blocking (d := t-1) (by omega) (by omega) (mass_nonneg _ _) hγ
    ((mul_le_mul_of_nonneg_left hpoint (by positivity)).trans h)

/-- Fixed matching number, star endpoint with the canonical initial segment. -/
theorem small_star (t : ℕ) (ht : 3 ≤ t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k n : ℕ, 3 ≤ k → k*t ≤ n → n ≤ k*t + t - 2 →
      ∀ F : Family, F ⊆ slice n k → ¬ HasMatching F t →
        mass ((range n \ range (t-1)).powersetCard k) F ≤ ε → #F ≤ star n k t := by
  obtain ⟨ε, hε, h⟩ := small_star_on t ht
  refine ⟨ε, hε, ?_⟩
  intro k n hk hn hu
  have htn := (Nat.le_mul_of_pos_left t (show 0 < k by omega)).trans hn
  exact h k n hk hn (by omega) _ (range_mono (by omega)) (card_range _)

end
end FixT
