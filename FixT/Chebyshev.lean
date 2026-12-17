module

public import FixT.Enclosure

/-! A degree-four certificate with a Chebyshev remainder for the four
discarded powers. All proposed multipliers are arbitrary signed integers. -/

@[expose] public section
namespace FixT.Enclosure
noncomputable section
variable {x y z : ℝ}

def fifth (x : ℝ) := 16*x^5-20*x^3+5*x

theorem fifth_bound (hx : |x| ≤ 1) : |fifth x| ≤ 1 := by
  have hh : 1-fifth x^2 = (1-x^2)*(16*x^4-12*x^2+1)^2 := by unfold fifth; ring
  have hs : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have he := mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (16*x^4-12*x^2+1))
  have hh' : fifth x^2 ≤ 1 := by linarith only [hh,he]
  rw [abs_le]; constructor <;> nlinarith

structure Tail where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Tail.val (T : Tail) (x : ℝ) := T.a+x*(T.b+x*(T.c+x*T.d))
def Tail.size (T : Tail) := |T.a|+(|T.b|+(|T.c|+|T.d|))
theorem Tail.bound (hx : |x| ≤ 1) (T : Tail) : |T.val x| ≤ T.size :=
  Row.horner hx _ (Row.horner hx _ (Row.horner hx _ (by rw [Int.cast_abs])))

namespace Row

def reduced (A B C : Row) (T : Tail) :=
    |A.a*B.a-scale*C.a| +
    (|A.a*B.b+A.b*B.a-scale*C.b-5*T.a| +
    (|A.a*B.c+A.b*B.b+A.c*B.a-scale*C.c-5*T.b| +
    (|A.a*B.d+A.b*B.c+A.c*B.b+A.d*B.a-scale*C.d-5*T.c+20*T.a| +
    (|A.a*B.e+A.b*B.d+A.c*B.c+A.d*B.b+A.e*B.a-scale*C.e-5*T.d+20*T.b| +
    (|A.b*B.e+A.c*B.d+A.d*B.c+A.e*B.b+20*T.c-16*T.a| +
    (|A.c*B.e+A.d*B.d+A.e*B.c+20*T.d-16*T.b| +
    (|A.d*B.e+A.e*B.d-16*T.c| + |A.e*B.e-16*T.d|)))))))

theorem reduced_bound (hx : |x| ≤ 1) (A B C : Row) (T : Tail) :
    |A.val x * B.val x - (scale:ℝ)*C.val x| ≤ ((reduced A B C T+T.size : ℤ):ℝ) := by
  have hf : |(↑(A.e*B.e-16*T.d) : ℝ)| ≤ (↑|A.e*B.e-16*T.d| : ℝ) := by rw [Int.cast_abs]
  have hh := horner hx (A.a*B.a-scale*C.a)
    (horner hx (A.a*B.b+A.b*B.a-scale*C.b-5*T.a)
    (horner hx (A.a*B.c+A.b*B.b+A.c*B.a-scale*C.c-5*T.b)
    (horner hx (A.a*B.d+A.b*B.c+A.c*B.b+A.d*B.a-scale*C.d-5*T.c+20*T.a)
    (horner hx (A.a*B.e+A.b*B.d+A.c*B.c+A.d*B.b+A.e*B.a-scale*C.e-5*T.d+20*T.b)
    (horner hx (A.b*B.e+A.c*B.d+A.d*B.c+A.e*B.b+20*T.c-16*T.a)
    (horner hx (A.c*B.e+A.d*B.d+A.e*B.c+20*T.d-16*T.b)
    (horner hx (A.d*B.e+A.e*B.d-16*T.c) hf)))))))
  have hq : |T.val x * fifth x| ≤ T.size := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (fifth_bound hx)).trans (T.bound hx)
  rw [Int.cast_add]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le ..).trans (add_le_add hh hq))
  unfold val Tail.val fifth
  push_cast
  ring

variable {A B : Row}
def tightBudget (A B C : Row) (T : Tail) :=
  A.r*B.r + A.r*B.size + A.size*B.r + (reduced A B C T + T.size)

theorem Holds.tight (hx : |x| ≤ 1) (ha : Holds x y A) (hb : Holds x z B) (C : Row) (T : Tail)
    (hc : tightBudget A B C T ≤ scale*C.r) : Holds x (y*z) C := by
  have h : (A.r:ℝ)*B.r + A.r*B.size + A.size*B.r + (↑(reduced A B C T + T.size):ℝ) ≤
      (scale:ℝ)*C.r := by unfold tightBudget at hc; exact_mod_cast hc
  let u := scale*y - A.val x
  let v := scale*z - B.val x
  have he : (scale:ℝ)*(scale*(y*z) - C.val x) =
      u*v + u*B.val x + A.val x*v + (A.val x*B.val x - scale*C.val x) := by
    unfold u v; ring
  unfold Holds
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,he]
  refine le_trans ?_ h
  refine (abs_add_le ..).trans (add_le_add ?_ (reduced_bound hx A B C T))
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ha.nonneg
    · rw [abs_mul]; exact mul_le_mul ha (val_bound hx B) (abs_nonneg _) ha.nonneg
  · rw [abs_mul]; exact mul_le_mul (val_bound hx A) hb (abs_nonneg _)
      ((abs_nonneg _).trans (val_bound hx A))

theorem Holds.congr (ha : Holds x y A) (h : y = z) : Holds x z A := h ▸ ha

end Row
end
end FixT.Enclosure
