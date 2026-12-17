module

public import FixT.TruncManyLower

/-! Integer certificates for taking reciprocals of positive Taylor enclosures.
Validate the proposed polynomial by multiplying it back into the input. -/

@[expose] public section
namespace FixT.Enclosure.Row
noncomputable section

def exactPart (A : Row) := {A with r := 0}

def invCheck (A B : Row) : Prop :=
  0 < A.lower ∧ 0 ≤ B.r ∧
    6*budget A B.exactPart ⟨scale,0,0,0,0,0⟩ ≤ A.lower*B.r

instance (A B : Row) : Decidable (invCheck A B) := by unfold invCheck; infer_instance

theorem Holds.inverse {X y : ℝ} {A : Row} (hx : |X| ≤ 1)
    (hy : Holds X y A) (B : Row) (hc : invCheck A B) : Holds X y⁻¹ B := by
  let C : Row := ⟨scale,0,0,0,0,0⟩
  obtain ⟨hp,hr,hb⟩ := hc
  have hpos := hy.positive hx hp
  have hp' : 0 < (scale : ℝ)*y := mul_pos pos hpos
  have h₁ : 6*(budget A B.exactPart C : ℝ) ≤ (A.lower:ℝ)*B.r := by exact_mod_cast hb
  have h₂ : (budget A B.exactPart C : ℝ) ≤ ((scale:ℝ)*y)*B.r := by
    linarith only [h₁,mul_le_mul_of_nonneg_right (hy.lower_bound hx) (by exact_mod_cast hr : (0:ℝ) ≤ B.r)]
  have h₃ : |A.val X*B.val X-(scale:ℝ)*scale| ≤ residual A B.exactPart C := by
    simpa only [C,exactPart,val,Int.cast_zero,mul_zero,zero_add,add_zero] using
      residual_bound hx A B.exactPart C
  have h₄ : |((scale:ℝ)*y)*B.val X - (scale:ℝ)*scale| ≤ (budget A B.exactPart C : ℝ) := by
    rw [show ((scale:ℝ)*y)*B.val X - (scale:ℝ)*scale =
        ((scale:ℝ)*y-A.val X)*B.val X+(A.val X*B.val X-(scale:ℝ)*scale) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have h₅ := mul_le_mul hy (val_bound hx B) (abs_nonneg _) hy.nonneg
    apply (add_le_add h₅ h₃).trans_eq
    simp [budget,exactPart,size]
  unfold Holds
  apply le_of_mul_le_mul_left _ hp'
  rw [← abs_of_pos hp', ← abs_mul,abs_of_pos hp',show
    (scale:ℝ)*y*(scale*y⁻¹ - B.val X) = -((scale:ℝ)*y*B.val X - (scale:ℝ)*scale)
    by field_simp;ring,abs_neg]
  exact h₄.trans h₂

end
end FixT.Enclosure.Row

namespace FixT.Trunc.Many
noncomputable section

def remainder (s : ℕ) := (rho s / p s - 1/2 + p s/6)/(p s)^2
def rho₁ (s : ℕ) := 1/2 - p s/6 + remainder s * p s^2

theorem rho_eq {s : ℕ} (hs : 7 ≤ s) : rho s = p s*rho₁ s := by
  have hp := (g_range hs).1
  rw [rho₁,remainder,div_mul_cancel₀ _ (by positivity : p s^2 ≠ 0)]
  field_simp
  ring

theorem remainder_bounds {s : ℕ} (hs : 7 ≤ s) :
    11/100 ≤ remainder s ∧ remainder s ≤ 13/100 := by
  have hp := (g_range hs).1
  have hh := LogComparison.rho_bounds (by omega : 4 ≤ s)
  rw [remainder,le_div_iff₀ (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
  constructor <;> field_simp <;> linarith only [hh.1, hh.2]

end
end FixT.Trunc.Many
