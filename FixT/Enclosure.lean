module

public import FixT.AnalyticBounds

/-! Fixed-point Taylor certificates. A row represents a degree-four polynomial
with a uniform error on the unit ball. Python can choose any proposed row,
but the local arithmetic proof must verify all discarded coefficients. -/

@[expose] public section
namespace FixT.Enclosure

def scale : ℤ := 840000000000000

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  r : ℤ

namespace Row
variable {x y z : ℝ} {A B C : Row}

noncomputable def val (A : Row) (x : ℝ) :=
  A.a + x*(A.b + x*(A.c + x*(A.d + x*A.e)))

def size (A : Row) := |A.a| + (|A.b| + (|A.c| + (|A.d| + |A.e|)))

def Holds (x y : ℝ) (A : Row) : Prop := |(scale:ℝ)*y - A.val x| ≤ A.r

theorem pos : (0:ℝ) < scale := by norm_num [scale]

theorem horner (hx : |x| ≤ 1) (b : ℤ) {y : ℝ} {c : ℤ} (hy : |y| ≤ c) :
    |(b:ℝ) + x*y| ≤ ((|b| + c : ℤ) : ℝ) := by
  rw [Int.cast_add,Int.cast_abs]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

theorem val_bound (hx : |x| ≤ 1) (A : Row) : |A.val x| ≤ A.size :=
  horner hx _ (horner hx _ (horner hx _ (horner hx _ (by rw [Int.cast_abs]))))

theorem Holds.nonneg (ha : Holds x y A) : 0 ≤ (A.r:ℝ) := (abs_nonneg _).trans ha

def plus (A B : Row) : Row :=
  ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d,A.e+B.e,A.r+B.r⟩
def neg (A : Row) : Row := ⟨-A.a,-A.b,-A.c,-A.d,-A.e,A.r⟩

theorem Holds.add (ha : Holds x y A) (hb : Holds x z B) : Holds x (y+z) (plus A B) := by
  unfold Holds plus val at *
  push_cast
  rw [show (scale:ℝ)*(y+z) - _ =
    ((scale:ℝ)*y - A.val x) + ((scale:ℝ)*z - B.val x) by unfold val; ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)

theorem Holds.negate (ha : Holds x y A) : Holds x (-y) A.neg := by
  unfold Holds neg val
  push_cast
  rw [show (scale:ℝ)* -y - _ = -((scale:ℝ)*y - A.val x) by unfold val; ring,abs_neg]
  exact ha

theorem Holds.sub (ha : Holds x y A) (hb : Holds x z B) :
    Holds x (y-z) (plus A B.neg) := by rw [sub_eq_add_neg]; exact ha.add hb.negate

def residual (A B C : Row) :=
    |A.a*B.a-scale*C.a| +
    (|A.a*B.b+A.b*B.a-scale*C.b| +
    (|A.a*B.c+A.b*B.b+A.c*B.a-scale*C.c| +
    (|A.a*B.d+A.b*B.c+A.c*B.b+A.d*B.a-scale*C.d| +
    (|A.a*B.e+A.b*B.d+A.c*B.c+A.d*B.b+A.e*B.a-scale*C.e| +
    (|A.b*B.e+A.c*B.d+A.d*B.c+A.e*B.b| +
    (|A.c*B.e+A.d*B.d+A.e*B.c| +
    (|A.d*B.e+A.e*B.d| + |A.e*B.e|)))))))

theorem residual_bound (hx : |x| ≤ 1) (A B C : Row) :
    |A.val x * B.val x - (scale:ℝ)*C.val x| ≤ residual A B C := by
  have hf : |(↑(A.e*B.e) : ℝ)| ≤ (↑|A.e*B.e| : ℝ) := by rw [Int.cast_abs]
  have hh := horner hx (A.a*B.a-scale*C.a)
    (horner hx (A.a*B.b+A.b*B.a-scale*C.b)
    (horner hx (A.a*B.c+A.b*B.b+A.c*B.a-scale*C.c)
    (horner hx (A.a*B.d+A.b*B.c+A.c*B.b+A.d*B.a-scale*C.d)
    (horner hx (A.a*B.e+A.b*B.d+A.c*B.c+A.d*B.b+A.e*B.a-scale*C.e)
    (horner hx (A.b*B.e+A.c*B.d+A.d*B.c+A.e*B.b)
    (horner hx (A.c*B.e+A.d*B.d+A.e*B.c)
    (horner hx (A.d*B.e+A.e*B.d) hf)))))))
  refine le_trans (le_of_eq (congrArg abs ?_)) hh
  unfold val
  push_cast
  ring

def budget (A B C : Row) :=
  A.r*B.r + A.r*B.size + A.size*B.r + residual A B C

theorem Holds.mul (hx : |x| ≤ 1) (ha : Holds x y A) (hb : Holds x z B) (C : Row)
    (hc : budget A B C ≤ scale*C.r) : Holds x (y*z) C := by
  have h : (A.r:ℝ)*B.r + A.r*B.size + A.size*B.r + residual A B C ≤ (scale:ℝ)*C.r := by
    unfold budget at hc
    exact_mod_cast hc
  let u := scale*y - A.val x
  let v := scale*z - B.val x
  have he : (scale:ℝ)*(scale*(y*z) - C.val x) =
      u*v + u*B.val x + A.val x*v + (A.val x*B.val x - scale*C.val x) := by
    unfold u v; ring
  unfold Holds
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← abs_of_pos pos, ← abs_mul,abs_of_pos pos,he]
  refine le_trans ?_ h
  refine (abs_add_le ..).trans (add_le_add ?_ (residual_bound hx ..))
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ha.nonneg
    · rw [abs_mul]; exact mul_le_mul ha (val_bound hx B) (abs_nonneg _) ha.nonneg
  · rw [abs_mul]; exact mul_le_mul (val_bound hx A) hb (abs_nonneg _)
      ((abs_nonneg _).trans (val_bound hx A))

theorem Holds.const (x y : ℝ) (a r : ℤ) (h : |(scale:ℝ)*y - a| ≤ r) :
    Holds x y ⟨a,0,0,0,0,r⟩ := by simpa [Holds,val] using h

theorem Holds.range (x : ℝ) {y : ℝ} (a r : ℤ)
    (h₁ : ((a-r:ℤ):ℝ) ≤ scale*y) (h₂ : scale*y ≤ ((a+r:ℤ):ℝ)) :
    Holds x y ⟨a,0,0,0,0,r⟩ := by
  apply Holds.const
  push_cast at h₁ h₂
  rw [abs_le]; constructor <;> linarith

/-- Six times the least Bernstein coefficient on [-1,1] with the error removed. -/
def lower (A : Row) : ℤ :=
  min (min (6*(A.a-A.b+A.c-A.d+A.e)) (6*A.a - 3*A.b + 3*A.d - 6*A.e))
    (min (6*A.a-2*A.c+6*A.e)
      (min (6*A.a + 3*A.b - 3*A.d - 6*A.e) (6*(A.a+A.b+A.c+A.d+A.e)))) - 6*A.r

theorem lower_val (hx : |x| ≤ 1) (A : Row) :
    (A.lower:ℝ) + 6 * A.r ≤ 6 * A.val x := by
  let m := A.lower + 6*A.r
  have he : m =
      min (min (6*(A.a-A.b+A.c-A.d+A.e)) (6*A.a-3*A.b+3*A.d-6*A.e))
      (min (6*A.a-2*A.c+6*A.e) (min (6*A.a+3*A.b-3*A.d-6*A.e)
        (6*(A.a+A.b+A.c+A.d+A.e)))) := sub_add_cancel .. 
  have h := he.le
  simp only [le_min_iff] at h
  obtain ⟨⟨ha,hb⟩,hc,hd,he'⟩ := h
  have ha' := Int.cast_le (R := ℝ) |>.mpr ha
  have hb' := Int.cast_le (R := ℝ) |>.mpr hb
  have hc' := Int.cast_le (R := ℝ) |>.mpr hc
  have hd' := Int.cast_le (R := ℝ) |>.mpr hd
  have he'' := Int.cast_le (R := ℝ) |>.mpr he'
  have hp : 0 ≤ 1+x := by linarith [abs_le.mp hx]
  have hn : 0 ≤ 1-x := by linarith [abs_le.mp hx]
  rw [show (A.lower:ℝ) + 6*A.r = m by unfold m; push_cast; ring]
  push_cast at ha' hb' hc' hd' he''
  unfold val
  linarith only [mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (1-x)^4),
    mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (1+x)*(1-x)^3),
    mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (1+x)^2*(1-x)^2),
    mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (1+x)^3*(1-x)),
    mul_le_mul_of_nonneg_right he'' (by positivity : 0 ≤ (1+x)^4)]

theorem Holds.lower_bound (hx : |x| ≤ 1) (ha : Holds x y A) :
    (A.lower:ℝ) ≤ 6*scale*y := by
  linarith only [lower_val hx A,(abs_le.mp ha).1]

theorem Holds.positive (hx : |x| ≤ 1) (ha : Holds x y A) (hc : 0 < A.lower) : 0 < y := by
  have hh : (0:ℝ) < A.lower := Int.cast_pos.mpr hc
  exact pos_of_mul_pos_right (hh.trans_le (ha.lower_bound hx)) (by have := pos; positivity)

end Row
end FixT.Enclosure
