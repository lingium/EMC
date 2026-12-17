module

public import LargeKT.DenseCase
public import LargeKT.Halves

/-!
# Bisecting a dense counterexample

When no vertex has high missing degree, control the overall defect and the link of
the original largest vertex in both halves. Two completions combine into a perfect
matching on the original ground. Otherwise a smaller counterexample retains the
induction hypotheses.
-/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

namespace DenseCase

variable {s m : ℕ}

private theorem split_sqrt_bound {a b : ℝ} (ha : 0 ≤ a)
    (h : b ≤ a + (1 / 10) * Real.sqrt a / Real.sqrt s)
    (hs : 1 ≤ s) (hm : 1 ≤ m) (hms : 3 * m ≤ 2 * s)
    (hsmall : Real.sqrt a ≤ 1 / 10 ^ 45 + 1 / (2 * Real.sqrt s)) :
    Real.sqrt b ≤ 1 / 10 ^ 45 + 1 / (2 * Real.sqrt m) := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hms' : 3 * (m : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hms
  have hsqrt : (11 : ℝ) / 10 * Real.sqrt m ≤ Real.sqrt s := by
    rw [Real.le_sqrt (by positivity) hs'.le, mul_pow, Real.sq_sqrt hm'.le]
    linarith
  have herr : Real.sqrt b ≤ Real.sqrt a + 1 / (20 * Real.sqrt s) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, h.trans ?_⟩
    rw [add_sq, Real.sq_sqrt ha]
    have heq : 1 / 10 * Real.sqrt a / Real.sqrt s =
        2 * Real.sqrt a * (1 / (20 * Real.sqrt s)) := by ring
    rw [heq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hrec : 1 / (2 * Real.sqrt s) + 1 / (20 * Real.sqrt s) ≤
      1 / (2 * Real.sqrt m) := by
    field_simp
    linarith
  linarith

private theorem child_density (b : DenseCase s) {U : Edge}
    (hU : density U b.k b.D ≤ b.β + 1 / 10 * Real.sqrt b.β / Real.sqrt s) :
    density U b.k b.D ≤ 2 / 10 ^ 88 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr b.hs
  have h1 := Real.sqrt_le_sqrt b.lower
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg b.β)
  rw [← sq, Real.sq_sqrt b.pos.le] at h2
  rw [div_eq_mul_inv] at hU h2
  linarith [b.tiny]

private theorem child_of_split (b : DenseCase s) {U : Edge} {i : ℕ}
    (hlast : ∀ j ∈ b.Q, j ≤ i) (hU : U ⊆ b.Q) (hsize : #U = b.k * m)
    (hm : 100 ≤ m) (hms : 3 * m ≤ 2 * s)
    (hD : density U b.k b.D ≤ b.β + 1 / 10 * Real.sqrt b.β / Real.sqrt s)
    (hZ : density U (b.k - 1) (missingLink b.Q b.k b.F i) ≤ 1 / 10)
    (hfree : ¬ HasMatching (U.powersetCard b.k ∩ b.F) m) :
    Nonempty (DenseCase m) := by
  have hm' : 1 ≤ m := by omega
  refine ⟨⟨b.k, b.n, U, b.F, b.hk, hm', hsize, hU.trans b.ground, b.uniform,
    b.shifted, hfree, split_sqrt_bound b.pos.le hD b.hs hm' hms b.small, ?_⟩⟩
  intro j hj
  have hj' := loss_after_restriction ((by decide : 2 ≤ 3).trans b.hk) hm'
    hsize b.uniform b.shifted b.ground hU hj (hlast _ (hU hj))
  have hrec : (1 : ℝ) / m ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hsmall := child_density b hD
  change pointDensity U b.k b.D j + 10 ^ 35 * density U b.k b.D ≤ 99 / 100
  change pointDensity U b.k b.D j ≤ _ at hj'
  linarith

private theorem combine_halves (b : DenseCase s) {A : Edge} (hA : A ⊆ b.Q)
    (hleft : HasMatching (A.powersetCard b.k ∩ b.F) (s / 2))
    (hright : HasMatching ((b.Q \ A).powersetCard b.k ∩ b.F) (s - s / 2)) : False := by
  obtain ⟨X, hX, hd⟩ := hleft
  apply b.free
  refine join_matchings (k := b.k) (W := b.Q \ A) (s := s - s / 2)
    (Nat.add_sub_of_le (Nat.div_le_self s 2)) X ?_ hd ?_ ?_
  · intro j
    exact inter_subset_inter_right (powersetCard_mono hA) (hX j)
  · intro j
    exact disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp hy).2 ((mem_powersetCard.mp (mem_inter.mp (hX j)).1).1 hx)
  · apply hright.mono
    intro E hE
    obtain ⟨hpow, hf⟩ := mem_inter.mp hE
    exact mem_inter.mpr ⟨hpow, mem_inter.mpr ⟨powersetCard_mono (sdiff_subset ..) hpow, hf⟩⟩

/-- The low-degree case gives a dense counterexample with a strictly smaller matching
parameter. -/
theorem split (b : DenseCase s)
    (hdeg : ∀ i ∈ b.Q, pointDensity b.Q b.k b.D i ≤ 1 / 10 ^ 30) :
    ∃ m < s, Nonempty (DenseCase m) := by
  have hs := b.large
  have hk := b.hk
  have hne : b.Q.Nonempty := card_pos.mp (by rw [b.size]; exact Nat.mul_pos (by omega) b.hs)
  let i := b.Q.max' hne
  have hi : i ∈ b.Q := b.Q.max'_mem hne
  have hlast : ∀ j ∈ b.Q, j ≤ i := fun _ hj => b.Q.le_max' _ hj
  let Z := missingLink b.Q b.k b.F i
  have hZ : density b.Q (b.k - 1) Z ≤ 1 / 10 ^ 20 := by
    have h := last_loss_on_full (by omega : 2 ≤ b.k) b.hs b.size b.ground hi b.F
    have hrec : (1 : ℝ) / s ≤ 1 / 10 ^ 88 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
    change density b.Q (b.k - 1) Z ≤ pointDensity b.Q b.k b.D i + 1 / (s : ℝ) at h
    linarith [hdeg i hi]
  have hD : density b.Q b.k b.D ≤ 1 / 10 ^ 30 := b.tiny.trans (by norm_num)
  obtain ⟨A, hA, hcard, hgood⟩ :=
    balanced_halves hk (by omega) b.size b.D Z hD hdeg hZ
  by_cases hleft : HasMatching (A.powersetCard b.k ∩ b.F) (s / 2)
  · have hright := combine_halves b hA hleft
    have hsize : #(b.Q \ A) = b.k * (s - s / 2) := by
      rw [card_sdiff_of_subset hA, b.size, hcard, Nat.mul_sub]
    obtain ⟨hl, hr⟩ := hgood (b.Q \ A) (by simp)
    exact ⟨s - s / 2, by omega, child_of_split b hlast (sdiff_subset ..) hsize
      (by omega) (by omega) hl hr hright⟩
  · obtain ⟨hl, hr⟩ := hgood A (by simp)
    exact ⟨s / 2, by omega, child_of_split b hlast hA hcard (by omega) (by omega) hl hr hleft⟩

end DenseCase

end

end LargeKT

