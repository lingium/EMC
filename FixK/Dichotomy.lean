module

public import FixK.Profiles

/-! Quantitative classification at the two crossing sizes. -/

@[expose] public section

open Finset LargeKT SharpTailMatching.Matching

namespace FixK

noncomputable section

variable (s : System)

private theorem sizes :
    s.k ≤ s.b.n ∧ s.t ≤ s.b.n ∧ (s.b.n : ℝ) ≤ (s.k+1 : ℝ)*s.t := by
  have ht := s.b.ht
  have hk := s.b.hk
  exact ⟨(Nat.le_mul_of_pos_right _ (by omega : 0 < s.t)).trans s.b.hn,
    (Nat.le_mul_of_pos_left _ (by omega : 0 < s.k)).trans s.b.hn,
    by exact_mod_cast s.upper_size⟩

private theorem mean_estimate {η δ : ℝ} (c : Cover s.b.n s.k s.b.F δ)
    (hη : 0 < η) (hd : δ ≤ η*s.b.n) (h1 : 1 ≤ η*s.b.n)
    (hm : |(∑ v ∈ range s.b.n, c.w v) - (↑(s.t-1 : ℕ) : ℝ)| ≤ η*s.b.n)
    (f : Fin s.t → ℝ) (D : ℝ) (hD : D ≤ 4*η*s.b.n)
    (hf : ∀ i, f i ≤ s.k * (1 - c.a i + (s.k : ℝ)/s.b.n * D)) :
    s.mean f ≤ s.k * (3*(s.k+1 : ℝ) + 4*s.k) * η := by
  obtain ⟨hkn, _, hn⟩ := sizes s
  have hk := s.b.hk
  have ht := s.b.ht
  have htr : (0 : ℝ) < s.t := Nat.cast_pos.mpr (by omega)
  have hnr : (0 : ℝ) < s.b.n := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ s.t), Nat.cast_one] at hm
  have hdef : (s.t : ℝ) - ∑ i, c.a i ≤ 3 * η * (s.k+1 : ℝ) * s.t := by
    linarith [c.budget, (abs_le.mp hm).1, mul_le_mul_of_nonneg_left hn hη.le]
  have hdev : (s.k : ℝ)/s.b.n * D ≤ 4*η*s.k :=
    (mul_le_mul_of_nonneg_left hD (by positivity : (0:ℝ) ≤ (s.k : ℝ)/s.b.n)).trans_eq
      (by field_simp)
  have hh := sum_le_sum (s := univ) fun i _ => hf i
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hh
  apply (div_le_iff₀ htr).mpr
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hdef
    (mul_le_mul_of_nonneg_left hdev htr.le)) (Nat.cast_nonneg _)).trans
  exact le_of_eq (by ring)

private theorem classify {η δ : ℝ} (c : Cover s.b.n s.k s.b.F δ)
    (hη : 0 < η) (hd : δ ≤ η*s.b.n) (h1 : 1 ≤ η*s.b.n)
    (hm : |(∑ v ∈ range s.b.n, c.w v) - (↑(s.t-1 : ℕ) : ℝ)| ≤ η*s.b.n)
    (hc : (∑ v ∈ range s.b.n, twoAtomCost 1 (c.w v)) ≤ η*s.b.n ∨
          (∑ v ∈ range s.b.n, twoAtomCost (s.k : ℝ)⁻¹ (c.w v)) ≤ η*s.b.n) :
    min s.outsideClique s.outsideStar ≤ s.k * (3*(s.k+1 : ℝ) + 4*s.k) * η := by
  obtain ⟨hkn, htn, _⟩ := sizes s
  have hk := s.b.hk
  have ht := s.b.ht
  rcases hc with hc | hc
  · apply min_le_of_right_le
    refine mean_estimate s c hη hd h1 hm _ _ ?_ (star_mass c s.b.hk hkn)
    apply (step_distance ((Nat.sub_le ..).trans htn) zero_le_one c.w c.sorted c.nonneg).trans
    rw [one_mul]
    linarith
  · apply min_le_of_left_le
    refine mean_estimate s c hη hd h1 hm _ _ ?_ (clique_mass c s.b.hk hkn s.b.uniform _)
    have hkj : (1 : ℝ) ≤ s.k := by exact_mod_cast (by omega : 1 ≤ s.k)
    have hkp : (0 : ℝ) < s.k := by linarith
    apply (step_distance ((Nat.sub_le ..).trans s.b.hn) (inv_nonneg.mpr hkp.le)
      c.w c.sorted c.nonneg).trans
    have hkt : 1 ≤ s.k*s.t := Nat.mul_pos (by omega) (by omega)
    rw [Nat.cast_sub hkt, Nat.cast_mul, Nat.cast_one, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hkp.ne', one_mul, mul_one]
    rw [Nat.cast_sub (by omega : 1 ≤ s.t), Nat.cast_one] at hm
    have hi := inv_le_one_of_one_le₀ hkj
    have hi' := inv_nonneg.mpr hkp.le
    have herr : |(∑ v ∈ range s.b.n, c.w v) - (s.t - (s.k : ℝ)⁻¹)| ≤ 2*η*s.b.n := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hm
      apply abs_le.mpr
      constructor <;> linarith
    linarith

/-- Every strict obstruction of fixed rank has small mean outside mass for
one common initial clique or one common initial star. -/
theorem dichotomy {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ s : System, s.k = k → T ≤ s.t →
      min s.outsideClique s.outsideStar ≤ ε := by
  let A := (k : ℝ) * (3*(k+1 : ℝ) + 4*k)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hA : 0 < A := by unfold A; positivity
  let η := ε/A
  have hη : 0 < η := div_pos hε hA
  obtain ⟨δ, hd, law⟩ := rigid_weights hk hη
  let ρ := min η (δ/2)
  have hρ : 0 < ρ := lt_min hη (by positivity)
  obtain ⟨T, hT, hcov⟩ := common_cover hk hρ
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ)^2 / ρ)
  refine ⟨max T N, by omega, ?_⟩
  rintro s rfl ht
  obtain ⟨_, htn, _⟩ := sizes s
  have hnn : (N : ℝ) ≤ s.b.n := by exact_mod_cast (by omega : N ≤ s.b.n)
  have hsmall := (div_lt_iff₀' hρ).mp (hN.trans_le hnn)
  have h1 : 1 ≤ ρ*s.b.n := by
    have hk1 : (2 : ℝ) ≤ s.k := by exact_mod_cast hk
    nlinarith
  have h2 : ρ*s.b.n ≤ η*s.b.n := mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)
  have h3 : ρ*s.b.n ≤ δ/2*s.b.n := mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htn) hρ.le
  obtain ⟨c⟩ := hcov s.t s.b.n (by omega) s.b.hn s.b.F s.b.uniform s.b.shifted s.b.free
  obtain ⟨i, hi⟩ := c.top
  have hsum : ∑ i, c.a i ≤ (s.t : ℝ) := by
    simpa using sum_le_sum (s := univ) (fun j _ => c.threshold_le j)
  have hbudget : ∑ v ∈ range s.b.n, c.w v ≤ (↑(s.t-1 : ℕ) : ℝ) + δ*s.b.n := by
    rw [Nat.cast_sub (by omega : 1 ≤ s.t), Nat.cast_one]
    linarith [c.budget]
  obtain ⟨hm, hc⟩ := law s.t s.b.n s.b.ht s.b.hn (by linarith)
    (s.b.F i) (s.b.uniform i) (by rw [s.b.size]; omega) c.w c.nonneg c.le_one hbudget
    (fun E he => hi ▸ c.edge i E he)
  exact (classify s c hη (h4.trans h2) (h1.trans h2) hm hc).trans_eq (mul_div_cancel₀ ε hA.ne')

end
end FixK
