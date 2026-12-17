module

public import FixT.Enclosure

/-! Cubic intervals specialized to the conditional bias. -/

@[expose] public section
open Real
namespace FixT.LogComparison
noncomputable section
variable {s : ℕ}

def invLo (g : ℝ) := 1+g/2+7*g^2/24+18/100*g^3
def invHi (g : ℝ) := 1+g/2+7*g^2/24+24/100*g^3

theorem inv_bounds (hs : 4 ≤ s) :
    exp (-1)*invLo (p s) ≤ 1-x s ∧ 1-x s ≤ exp (-1)*invHi (p s) := by
  have ht : 3 ≤ s := by omega
  have hp := (probs ht).1.le
  have hu : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hh : 1-x s = (1+odds s)⁻¹ := by
    rw [(parameter_identities ht).1,inv_inv,x,sub_sub_cancel]
    rw [show 1-p s = q s by linarith [(probs ht).2.2]]
  have h₁ : invLo (p s)*cMax.val (p s) ≤ 1 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp 3)
      (Bernstein.reciprocal_lower _ hp hu).le
    unfold invLo Approx.val cMax
    dsimp
    linarith only [h]
  have h₂ : 1 ≤ invHi (p s)*cMin.val (p s) := by
    have h := mul_nonneg (pow_nonneg hp 3) (Bernstein.reciprocal_upper _ hp hu).le
    unfold invHi Approx.val cMin
    dsimp
    linarith only [h]
  obtain ⟨hl,hr⟩ := (cubic_bounds hs).1
  have he := (group_pos ht).1
  rw [hh,← one_div,le_div_iff₀ he,div_le_iff₀ he,exp_neg]
  have hx := exp_pos 1
  constructor
  · apply (mul_le_mul_of_nonneg_left hr
      (by unfold invLo; positivity : 0 ≤ (exp 1)⁻¹ * invLo (p s))).trans
    calc
      _ = invLo (p s)*cMax.val (p s) := by field_simp
      _ ≤ 1 := h₁
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl
      (by unfold invHi; positivity : 0 ≤ (exp 1)⁻¹ * invHi (p s)))
    exact h₂.trans_eq (by field_simp)

theorem exp_precise :
    271828182/100000000 < exp 1 ∧ exp 1 < 271828183/100000000 ∧
    36787944/100000000 < exp (-1) ∧ exp (-1) < 36787945/100000000 := by
  rw [exp_neg,← one_div,lt_div_iff₀ (exp_pos 1),div_lt_iff₀ (exp_pos 1)]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [exp_one_gt_d9,exp_one_lt_d9]

theorem polynomial_bounds (hs : 4 ≤ s) :
    let g := p s
    (271828182/100000000*cMin.val g - 1 ≤ odds s ∧
      odds s ≤ 271828183/100000000*cMax.val g - 1) ∧
    (36787944/100000000*bMin.val g ≤ baseMass s ∧
      baseMass s ≤ 36787945/100000000*bMax.val g) ∧
    (36787944/100000000*invLo g ≤ 1-x s ∧ 1-x s ≤ 36787945/100000000*invHi g) := by
  have hp := (probs (by omega : 3 ≤ s)).1.le
  have hg : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have h₂ : p s^2 ≤ 1/16 := by nlinarith
  have h₃ : p s^3 ≤ 1/64 := by nlinarith
  have hC : 0 ≤ cMin.val (p s) ∧ 0 ≤ cMax.val (p s) ∧
      0 ≤ bMin.val (p s) ∧ 0 ≤ bMax.val (p s) := by
    norm_num [cMin,cMax,bMin,bMax,Approx.val]
    constructor <;> repeat' first | constructor | linarith [pow_nonneg hp 3]
  obtain ⟨e1,e2,e3,e4⟩ := exp_precise
  obtain ⟨⟨hc₁,hc₂⟩,⟨hb₁,hb₂⟩,_⟩ := cubic_bounds hs
  obtain ⟨hi₁,hi₂⟩ := inv_bounds hs
  exact ⟨⟨by linarith only [hc₁,mul_le_mul_of_nonneg_right e1.le hC.1],
    by linarith only [hc₂,mul_le_mul_of_nonneg_right e2.le hC.2.1]⟩,
    ⟨(mul_le_mul_of_nonneg_right e3.le hC.2.2.1).trans hb₁,
      hb₂.trans (mul_le_mul_of_nonneg_right e4.le hC.2.2.2)⟩,
    ⟨(mul_le_mul_of_nonneg_right e3.le (by unfold invLo; positivity)).trans hi₁,
      hi₂.trans (mul_le_mul_of_nonneg_right e4.le (by unfold invHi; positivity))⟩⟩

end
end FixT.LogComparison
