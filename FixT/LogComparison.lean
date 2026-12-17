module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Polynomial comparison of logarithms. Multiplication by g removes the
singularity at zero. Two derivatives leave a rational expression. -/

@[expose] public section
open Set Real
namespace FixT.LogComparison
noncomputable section

structure Approx where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Approx
variable (P : Approx)

def val (g : ℝ) := 1 + P.a*g + P.b*g^2 + P.c*g^3 + P.d*g^4
def slope (g : ℝ) := P.a + 2*P.b*g + 3*P.c*g^2 + 4*P.d*g^3
def second (g : ℝ) := 2*P.b + 6*P.c*g + 12*P.d*g^2

theorem deriv_val (g : ℝ) : HasDerivAt P.val (P.slope g) g := by
  have h := hasDerivAt_id' g
  have hd := ((((h.const_mul P.a).const_add 1).add ((h.pow 2).const_mul P.b)).add
    ((h.pow 3).const_mul P.c)).add ((h.pow 4).const_mul P.d)
  convert hd using 1
  · rfl
  unfold slope
  norm_num
  ring

theorem deriv_slope (g : ℝ) : HasDerivAt P.slope (P.second g) g := by
  have h := hasDerivAt_id' g
  have hd := (((h.const_mul (2*P.b)).const_add P.a).add
    ((h.pow 2).const_mul (3*P.c))).add ((h.pow 3).const_mul (4*P.d))
  convert hd using 1
  · rfl
  unfold second
  norm_num
  ring

def gap (a b g : ℝ) :=
  -a*(1-g)*log (1-g) - b*log (1+g) - g*(a-b+log (P.val g))

def first (a b g : ℝ) :=
  a*(1+log (1-g)) - b/(1+g) - (a-b+log (P.val g)) - g*(P.slope g/P.val g)

def curvature (a b g : ℝ) :=
  (-a*(1+g)^2 + b*(1-g))*P.val g^2 -
    (1-g)*(1+g)^2*(2*P.slope g*P.val g + g*(P.second g*P.val g - P.slope g^2))

theorem deriv_gap (a b g : ℝ) (hm : 0 < 1-g) (hp : 0 < 1+g) (hv : 0 < P.val g) :
    HasDerivAt (P.gap a b) (P.first a b g) g := by
  have h := hasDerivAt_id' g
  have u := h.const_sub 1
  have v := h.const_add 1
  have hd := (((u.const_mul (-a)).mul (u.log hm.ne')).sub
    ((v.log hp.ne').const_mul b)).sub (h.mul (((P.deriv_val g).log hv.ne').const_add (a-b)))
  convert hd using 1
  · rfl
  unfold first
  field_simp
  ring

theorem deriv_first (a b g : ℝ) (hm : 0 < 1-g) (hp : 0 < 1+g) (hv : 0 < P.val g) :
    HasDerivAt (P.first a b) (P.curvature a b g / ((1-g)*(1+g)^2*P.val g^2)) g := by
  have h := hasDerivAt_id' g
  have u := h.const_sub 1
  have v := h.const_add 1
  have hd := (((((u.log hm.ne').const_add 1).const_mul a).sub
    ((hasDerivAt_const g b).div v hp.ne')).sub
    (((P.deriv_val g).log hv.ne').const_add (a-b))).sub
    (h.mul ((P.deriv_slope g).div (P.deriv_val g) hv.ne'))
  convert hd using 1
  · rfl
  unfold curvature
  simp only [Pi.div_apply]
  field_simp
  ring

end Approx

theorem nonneg {f f' : ℝ → ℝ} {u : ℝ}
    (hd : ∀ g ∈ Icc 0 u, HasDerivAt f (f' g) g)
    (h0 : f 0 = 0) (hs : ∀ g ∈ Icc 0 u, 0 ≤ f' g) :
    ∀ g ∈ Icc 0 u, 0 ≤ f g := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 u)
    (fun g hg => (hd g hg).continuousAt.continuousWithinAt)
    (fun g hg => (hd g (interior_subset hg)).hasDerivWithinAt)
    (fun g hg => hs g (interior_subset hg))
  intro g hg
  exact h0.ge.trans (hm (left_mem_Icc.mpr (hg.1.trans hg.2)) hg hg.1)

theorem compare (P : Approx) (a b sign u : ℝ) (hu : u < 1)
    (hv : ∀ g ∈ Icc 0 u, 0 < P.val g)
    (hc : ∀ g ∈ Icc 0 u, 0 ≤ sign * P.curvature a b g) :
    ∀ g ∈ Icc 0 u, 0 ≤ sign * P.gap a b g := by
  have hh {g} (h : g ∈ Icc 0 u) : 0 < 1-g ∧ 0 < 1+g := by
    constructor <;> linarith [h.1,h.2]
  apply nonneg (f' := fun g => sign * P.first a b g)
  · exact fun g hg => (P.deriv_gap a b g (hh hg).1 (hh hg).2 (hv g hg)).const_mul _
  · simp [Approx.gap]
  apply nonneg (f' := fun g => sign * (P.curvature a b g / ((1-g)*(1+g)^2*P.val g^2)))
  · exact fun g hg => (P.deriv_first a b g (hh hg).1 (hh hg).2 (hv g hg)).const_mul _
  · simp [Approx.first,Approx.val]
  · intro g hg
    rw [← mul_div_assoc]
    exact div_nonneg (hc g hg)
      (mul_nonneg (mul_nonneg (hh hg).1.le (sq_nonneg _)) (sq_nonneg _))

end
end FixT.LogComparison
