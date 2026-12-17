module

public import FixT.ThreeUpper

/-! Multiplication by the first Fourier component at bias one third. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

variable {V S : Edge} {i j : ℕ}

/-- At bias one third the repetition factor in the bit product is 1/√2. -/
def skew : ℝ := 3*sd (p 3)/2
theorem skew_pos : 0 < skew := by
  have := sd_pos bias_pos bias_lt
  unfold skew
  positivity
theorem skew_sq : skew^2 = 1/2 := by
  rw [skew,div_pow,mul_pow,sd_sq bias_pos bias_lt]
  norm_num [p]
theorem bit_sq (i : ℕ) (A : Edge) :
    bit (p 3) i A ^ 2 = 1 + skew * bit (p 3) i A := by
  have hp := sd_pos bias_pos bias_lt
  have hs := sd_sq bias_pos bias_lt
  unfold bit skew
  split <;> field_simp <;> rw [hs] <;> norm_num [p]

theorem coeff_bit_mul (f : Edge → ℝ) (i : ℕ) (V S : Edge) :
    coeff (p 3) V (fun A => f A * bit (p 3) i A) S =
      if i ∈ S then coeff (p 3) V f (S.erase i) + skew * coeff (p 3) V f S
      else coeff (p 3) V f (insert i S) := by
  unfold coeff
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,← bern_mul,← bern_add]
    apply bern_congr
    intro A _
    have he : chi (p 3) S A = bit (p 3) i A * chi (p 3) (S.erase i) A :=
      (mul_prod_erase _ _ hi).symm
    dsimp only
    rw [he]
    linarith only [congrArg (fun r => f A * r * chi (p 3) (S.erase i) A) (bit_sq i A)]
  rw [ite_eq_right hi]
  exact bern_congr fun A _ => by rw [chi_insert hi,mul_assoc]

theorem coeff_one (hs : S ⊆ V) :
    coeff (p 3) V (fun _ => 1) S = if S = ∅ then 1 else 0 := by
  by_cases he : S = ∅
  · subst S
    simp [bern_one]
  rw [ite_eq_right he,coeff]
  simp only [one_mul,mean_chi]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  exact prod_eq_zero hi (by simp [hs hi])

theorem coeff_bit (hi : i ∈ V) (hs : S ⊆ V) :
    coeff (p 3) V (bit (p 3) i) S = if S = {i} then 1 else 0 := by
  have he := coeff_bit_mul (fun _ => 1) i V S
  simp only [one_mul,coeff_one hs,coeff_one ((erase_subset ..).trans hs),
    coeff_one (insert_subset hi hs),insert_ne_empty,ite_false] at he
  rw [he]
  by_cases h : i ∈ S
  · have h₁ : S ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,h⟩
    have h₂ : S.erase i = ∅ ↔ S = {i} := by
      constructor
      · intro h'
        exact (insert_erase h).symm.trans (by rw [h']; rfl)
      · rintro rfl; simp
    simp [h,h₁,h₂]
  · have hne : S ≠ {i} := fun e => h (e.symm ▸ mem_singleton_self _)
    simp [h,hne]

def lin (V : Edge) (f : ℕ → ℝ) (A : Edge) :=
  4/9 + ∑ i ∈ V, f i * bit (p 3) i A

theorem coeff_lin_mul (V S : Edge) (f : ℕ → ℝ) (g : Edge → ℝ) :
    coeff (p 3) V (fun A => g A * lin V f A) S =
      4/9 * coeff (p 3) V g S + ∑ i ∈ V, f i *
        (if i ∈ S then coeff (p 3) V g (S.erase i) + skew * coeff (p 3) V g S
         else coeff (p 3) V g (insert i S)) := by
  simp_rw [← coeff_bit_mul]
  unfold coeff
  rw [← bern_mul]
  simp_rw [← bern_mul]
  rw [← bern_sum _ _ V (fun i A => f i * (g A * bit (p 3) i A * chi (p 3) S A)),← bern_add]
  apply bern_congr
  intro A _
  dsimp only [lin]
  rw [mul_add,add_mul,mul_sum,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

theorem coeff_lin (hs : S ⊆ V) (f : ℕ → ℝ) :
    coeff (p 3) V (lin V f) S = (if S = ∅ then 4/9 else 0) +
      ∑ i ∈ V, if S = {i} then f i else 0 := by
  have h := coeff_lin_mul V S f (fun _ => 1)
  simp_rw [← coeff_bit_mul, one_mul] at h
  rw [h,coeff_one hs]
  congr 1
  · split <;> ring
  exact sum_congr rfl fun i hi => by rw [coeff_bit hi hs]; split <;> simp

theorem coeff_lin_single (hi : i ∈ V) (f : ℕ → ℝ) :
    coeff (p 3) V (lin V f) {i} = f i := by
  rw [coeff_lin (singleton_subset_iff.mpr hi)]
  simp [hi]

theorem coeff_lin_big (hs : S ⊆ V) (hh : 2 ≤ #S) (f : ℕ → ℝ) :
    coeff (p 3) V (lin V f) S = 0 := by
  have h₁ : S ≠ ∅ := by rintro rfl; simp at hh
  have h₂ (i : ℕ) : S ≠ {i} := by rintro rfl; simp at hh
  simp [coeff_lin hs,h₁,h₂]

end
end FixT.Three
