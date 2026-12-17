module

public import LargeKT.Comparison
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The unit Poisson comparison function

In the zero-penalty case, reduce the coefficient of `R f` to `5/6`. Eight
differentiations then suffice to prove the lower bound on the entire half-line.
-/

@[expose] public section

open Set Real

namespace LargeKT.Barrier

noncomputable section

def profile (s : ℝ) := (Real.exp (Real.exp (-s)) - 1) * Real.exp s

def decay (s : ℝ) := Real.exp (Real.exp (-s)) - profile s

theorem profile_zero : profile 0 = Real.exp 1 - 1 := by simp [profile]

theorem profile_deriv (s : ℝ) : HasDerivAt profile (-(decay s)) s := by
  have hid := hasDerivAt_id' s
  have h := (hid.neg.exp.exp.sub_const 1).mul hid.exp
  have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold profile decay
  convert h using 1
  simp only [Pi.neg_apply, profile]
  linarith only [congrArg (fun x => Real.exp (Real.exp (-s)) * x) he]

theorem profile_identity (s : ℝ) :
    Real.exp (-s) * profile s = Real.exp (Real.exp (-s)) - 1 := by
  rw [profile, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem decay_identity (s : ℝ) :
    decay s = 1 - (1 - Real.exp (-s)) * profile s := by
  unfold decay
  linarith [profile_identity s]

theorem profile_lower (s : ℝ) :
    1 + Real.exp (-s) / 2 + Real.exp (-s) ^ 2 / 6 ≤ profile s := by
  have h := Real.sum_le_exp_of_nonneg (Real.exp_pos (-s)).le 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (-s))).mp
  rw [profile_identity]
  linarith

theorem profile_one (s : ℝ) : 1 ≤ profile s :=
  le_trans (by linarith [Real.exp_pos (-s), sq_nonneg (Real.exp (-s))]) (profile_lower s)

theorem decay_nonneg (s : ℝ) : 0 ≤ decay s := by
  let x := Real.exp (-s)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (-s))).mp
  rw [decay, mul_sub, profile_identity, mul_zero]
  unfold x at h
  linarith

theorem profile_upper {s : ℝ} (hs : 0 ≤ s) : profile s ≤ Real.exp 1 :=
  le_trans (sub_nonneg.mp (decay_nonneg s))
    (Real.exp_le_exp.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)))

theorem decay_upper {s : ℝ} (hs : 0 ≤ s) :
    decay s ≤ (Real.exp (-s) + Real.exp (-s) ^ 2) / 2 := by
  have hx := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [decay_identity]
  have hR : 1 + Real.exp (-s) / 2 ≤ profile s :=
    le_trans (le_add_of_nonneg_right (by positivity)) (profile_lower s)
  linarith [mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hx)]

private def term (a b c n s : ℝ) := (a * s ^ 2 + b * s + c) * Real.exp (n * s)

private theorem term_deriv (a b c n s : ℝ) :
    HasDerivAt (term a b c n) (term (a*n) (2*a+b*n) (b+c*n) n s) s := by
  have hid := hasDerivAt_id' s
  have h := ((((hid.mul hid).const_mul a).add (hid.const_mul b)).add_const c).mul
    (hid.const_mul n).exp
  unfold term
  simp only [sq]
  convert h using 1
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

private def row (a b c d e f g h i j k s : ℝ) :=
  term a b c 3 s + term d e f 2 s + term g h i 1 s + (j*s+k)

private theorem row_nonneg (a b c d e f g h i j k : ℝ) (hz : 0 ≤ c + f + i + k)
    (hnext : ∀ s, 0 ≤ s → 0 ≤ row (a*3) (2*a+b*3) (b+c*3) (d*2) (2*d+e*2) (e+f*2)
      g (2*g+h) (h+i) 0 j s) : ∀ s, 0 ≤ s → 0 ≤ row a b c d e f g h i j k s := by
  let drow := row (a*3) (2*a+b*3) (b+c*3) (d*2) (2*d+e*2) (e+f*2) g (2*g+h) (h+i) 0 j
  have hd (s : ℝ) : HasDerivAt (row a b c d e f g h i j k) (drow s) s := by
    have hp := (((term_deriv a b c 3 s).add (term_deriv d e f 2 s)).add (term_deriv g h i 1 s)).add
      (((hasDerivAt_id' s).const_mul j).add_const k)
    simpa only [drow, row, mul_one, zero_mul, zero_add] using! hp
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (f := row a b c d e f g h i j k) (f' := drow)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hnext s (interior_subset hs))
  intro s hs
  exact le_trans (by simpa [row, term] using hz) (hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs)

private theorem polynomial_nonneg :
    ∀ s, 0 ≤ s → 0 ≤ row 1 0 (-6) 3 6 3 1 3 2 1 1 s := by
  iterate 8 apply row_nonneg <;> norm_num
  intro s hs
  unfold row term
  positivity


/-- `(1+s) R(s) f(s) ≥ 5s²/6`. Clearing the negative exponential gives exactly the
exponential polynomial above. -/
theorem profile_product {s : ℝ} (hs : 0 ≤ s) :
    5 / 6 * s ^ 2 ≤ (1 + s) * (profile s * unitExponent s) := by
  have hf : 0 ≤ unitExponent s := by unfold unitExponent; linarith [Real.add_one_le_exp (-s)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (profile_lower s) hf) (by positivity : 0 ≤ 1 + s))
  have hp := polynomial_nonneg s hs
  unfold row term at hp
  rw [show Real.exp (3 * s) = Real.exp s ^ 3 by simpa using Real.exp_nat_mul s 3,
    show Real.exp (2 * s) = Real.exp s ^ 2 by simpa using Real.exp_nat_mul s 2] at hp
  simp only [one_mul] at hp
  rw [unitExponent, Real.exp_neg]
  have hx := Real.exp_pos s
  field_simp
  linarith only [hp]

end

end LargeKT.Barrier

