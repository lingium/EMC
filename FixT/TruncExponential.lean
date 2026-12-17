module

public import FixT.TruncUpper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Rational Padé bounds for the exponential with integer rescaling. -/

@[expose] public section
open Real Set
namespace FixT.Trunc
noncomputable section

def num (x : ℝ) := 1+x/3
def den (x : ℝ) := 1-2*x/3+x^2/6
def expLo (m : ℕ) (x : ℝ) := (num (x/m)/den (x/m))^m

theorem den_pos (x : ℝ) : 0 < den x := by
  unfold den
  linarith only [sq_nonneg (x-2)]

private theorem support_line {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : Monotone d) (h₀ : d 0 = 0) (x : ℝ) : f 0 ≤ f x := by
  rcases le_total 0 x with h|h
  · have hm : MonotoneOn f (Icc 0 x) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc ..)
        (fun x _ => (hf x).continuousAt.continuousWithinAt)
        (fun x _ => (hf x).hasDerivWithinAt)
      exact fun _ hx => h₀.ge.trans (hd (interior_subset hx).1)
    exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  have hm : AntitoneOn f (Icc x 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hf x).deriv]
    exact (hd (interior_subset hx).2).trans_eq h₀
  exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

theorem exp_ratio (x : ℝ) : num x/den x ≤ exp x := by
  let f := fun y => exp y*den y-num y
  let d := fun y => exp y*(1/3-y/3+y^2/6)-1/3
  have hf (y) : HasDerivAt f (d y) y := by
    have h := hasDerivAt_id' y
    have hd := (((h.const_mul 2).div_const 3).const_sub 1).add ((h.pow 2).div_const 6)
    convert ((Real.hasDerivAt_exp y).mul hd).sub ((h.div_const 3).const_add 1) using 1
    · rfl
    unfold d
    norm_num
    ring
  have hd (y : ℝ) : HasDerivAt d (exp y*y^2/6) y := by
    have h := hasDerivAt_id' y
    have hh := ((h.div_const 3).const_sub (1/3)).add ((h.pow 2).div_const 6)
    convert ((Real.hasDerivAt_exp y).mul hh).sub_const (1/3) using 1
    norm_num
    ring
  have hm : Monotone d := monotone_of_deriv_nonneg
    (fun y => (hd y).differentiableAt) (fun y => by rw [(hd y).deriv]; positivity)
  have hx := support_line hf hm (by simp [d]) x
  rw [div_le_iff₀ (den_pos x)]
  simpa [f,den,num,sub_nonneg] using hx

theorem exp_lower {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : -(m:ℝ) ≤ x) :
    0 < expLo m x ∧ expLo m x ≤ exp x := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn : -1 ≤ x/m := (le_div_iff₀ hp).mpr (by linarith)
  have ht : 0 < num (x/m)/den (x/m) := div_pos (by unfold num;linarith) (den_pos _)
  unfold expLo
  refine ⟨pow_pos ht _, (pow_le_pow_left₀ ht.le (exp_ratio _) m).trans_eq ?_⟩
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne']

theorem exp_upper {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ≤ (m:ℝ)) :
    exp x ≤ 1/expLo m (-x) := by
  have he := exp_lower hm (neg_le_neg hx)
  rw [exp_neg] at he
  rw [le_div_iff₀ he.1]
  exact (mul_le_mul_of_nonneg_left he.2 (exp_pos _).le).trans_eq (mul_inv_cancel₀ (exp_pos _).ne')

end
end FixT.Trunc
