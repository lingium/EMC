module

public import FixT.TruncCompare

/-! Two squares for the upper bound. The parameters here are real, so
the same algebra applies before and after taking scalar limits. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section

/-- The rotation parameters and the linear coefficient of FZ in the common
square inequality. The shift τ is zero in the unshifted case. -/
structure Angle where
  r : ℝ
  s : ℝ
  l : ℝ
  m : ℝ
  η : ℝ
  ω : ℝ
  linZ : ℝ
  τ : ℝ

namespace Angle
variable (P : Angle)

def α := P.ω * P.s
def cut := P.r - P.α * P.τ
def d := P.η*P.m + P.ω*P.cut - P.linZ*P.s/2
def h := P.s*(P.ω-(1-P.η)*P.l)
def bias := P.m^2-P.d^2+P.cut^2-P.r^2
def slope := P.l*(P.d-P.m)+P.r-P.cut
def loss := 2*P.α*(P.r-P.m/P.l) + (P.α/P.l)^2 * P.τ
def reserve (c : ℝ) := c*(1-c)*(max (P.d-P.m) 0)^2

structure Valid : Prop where
  s_pos : 0 < P.s
  l_pos : 0 < P.l
  η_nonneg : 0 ≤ P.η
  ω_nonneg : 0 ≤ P.ω
  circle : P.η^2 + P.ω^2 = 1
  τ_nonneg : 0 ≤ P.τ

def cert (w z F : ℝ) :=
  (max (w-P.r) 0)^2 + (P.s*z+P.d-P.l*w)^2 +
    F*((P.linZ*P.s^2-2*P.h*w)*z + 2*P.slope*w + P.bias)

theorem mix (w z F : ℝ) :
    P.cert w z F = (1-F)*P.cert w z 0 + F*P.cert w z 1 := by
  unfold cert
  ring

theorem zero (w z : ℝ) : P.cert w z 0 = (max (w-P.r) 0)^2 + (P.s*z+P.d-P.l*w)^2 := by
  rw [cert,zero_mul,add_zero]

theorem zero_nonneg (w z : ℝ) : 0 ≤ P.cert w z 0 := by
  rw [zero]
  positivity

theorem one (hp : P.Valid) (w z : ℝ) :
    P.cert w z 1 = (P.l*w-P.m-P.η*P.s*z)^2 + (max (w-P.r) 0 - P.α*(z-P.τ))^2 +
      2*P.α*(z-P.τ)*max (P.r-w) 0 := by
  have h₁ : 2*P.s*P.d + P.linZ*P.s^2 = 2*P.η*P.s*P.m + 2*P.α*P.cut := by
    unfold d α; ring
  have h₂ : 2*P.s*P.l + 2*P.h = 2*P.η*P.s*P.l + 2*P.α := by unfold h α; ring
  have h₃ : P.s^2 = P.η^2*P.s^2 + P.α^2 := by
    unfold α
    linarith only [congrArg (fun x => x*P.s^2) hp.circle]
  have h₄ : max (w-P.r) 0 - max (P.r-w) 0 = w-P.r := by
    rcases le_total w P.r with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  unfold cert slope bias
  unfold cut at h₁ ⊢
  linear_combination z*h₁ - w*z*h₂ + z^2*h₃ + 2*P.α*(z-P.τ)*h₄

theorem reserve_nonneg {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) : 0 ≤ P.reserve c :=
  mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hc')) (sq_nonneg _)

theorem unshifted (hp : P.Valid) (hτ : P.τ = 0) {z c : ℝ} (hz : 0 ≤ z)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (w : ℝ) : P.reserve c ≤ P.cert w z c := by
  have hα : 0 ≤ P.α := mul_nonneg hp.ω_nonneg hp.s_pos.le
  have hη : P.η ≤ 1 := by nlinarith [hp.circle,sq_nonneg P.ω]
  let a := P.s*z+P.d-P.l*w
  let b := P.l*w-P.m-P.η*P.s*z
  have h₀ : a^2 ≤ P.cert w z 0 := by rw [zero]; exact le_add_of_nonneg_left (sq_nonneg _)
  have h₁ : b^2 ≤ P.cert w z 1 := by
    rw [P.one hp,hτ,sub_zero]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (le_max_right ..)))
  have hgap : (max (P.d-P.m) 0)^2 ≤ (a+b)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_right ..)]
    refine max_le (le_trans ?_ (le_abs_self _)) (abs_nonneg _)
    unfold a b
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hη) hp.s_pos.le) hz]
  rw [mix,reserve]
  apply (mul_le_mul_of_nonneg_left hgap (mul_nonneg hc (sub_nonneg.mpr hc'))).trans
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hc'))
    (mul_le_mul_of_nonneg_left h₁ hc))
  linarith only [sq_nonneg ((1-c)*a-c*b)]

theorem loss_nonneg (hp : P.Valid) (hcut : P.m/P.l ≤ P.r) : 0 ≤ P.loss :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hp.ω_nonneg hp.s_pos.le))
    (sub_nonneg.mpr hcut)) (mul_nonneg (sq_nonneg _) hp.τ_nonneg)

theorem shifted (hp : P.Valid) (hcut : P.m/P.l ≤ P.r) {z : ℝ} (hz : 0 ≤ z)
    (w : ℝ) : -P.loss * max (P.τ-z) 0 ≤ P.cert w z 1 := by
  let e := max (P.τ-z) 0
  let x := P.l*w-P.m-P.η*P.s*z
  have hl := hp.l_pos
  have hα : 0 ≤ P.α := mul_nonneg hp.ω_nonneg hp.s_pos.le
  have he : 0 ≤ e := le_max_right ..
  have hb : e ≤ P.τ := max_le (sub_le_self _ hz) hp.τ_nonneg
  rw [P.one hp]
  rcases le_total P.r w with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.loss_nonneg hp hcut)) he).trans
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [max_eq_left (sub_nonneg.mpr h)]
  have heq : x^2 - 2*P.α*e*(P.r-w) =
      (x+P.α*e/P.l)^2 - (P.α/P.l)^2*e^2 - 2*P.α*e*(P.r-P.m/P.l) +
      2*P.α*e*(P.η*P.s*z/P.l) := by
    unfold x
    field_simp
    ring
  have h₀ : -P.loss*e ≤ x^2 - 2*P.α*e*(P.r-w) := by
    rw [heq,loss]
    have hn := mul_nonneg (show 0 ≤ 2*P.α*e by positivity)
      (div_nonneg (mul_nonneg (mul_nonneg hp.η_nonneg hp.s_pos.le) hz) hl.le)
    linarith only [hn,sq_nonneg (x+P.α*e/P.l),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb he) (sq_nonneg (P.α/P.l))]
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (P.τ-z) 0)
    (mul_nonneg (show 0 ≤ 2*P.α by positivity) (sub_nonneg.mpr h))
  unfold x e at h₀
  linarith only [h₀,h₁,sq_nonneg (max (w-P.r) 0-P.α*(z-P.τ))]

end Angle
end
end FixT.Trunc
