module

public import FixT.Rate

/-! A rational form of the two square completions. R denotes the squared
radius. The test avoids taking a square root in the certificates. -/

@[expose] public section
namespace FixT.Quartic
noncomputable section

def f (β δ y : ℝ) := β*y+δ*y^2

def form (β δ Ω k R j A L y d : ℝ) :=
  (f β δ y-k)^2 + R*(y-j)^2 + (1+Ω)*d^2 + 2*d*(A+f β δ y-L*y)

structure Geometry (β δ Ω k R j A L η ω₂ : ℝ) : Prop where
  start : -1 < η
  radius : 0 < R
  delta : 0 < δ
  noise : 0 ≤ ω₂
  budget : η^2+ω₂ ≤ 1+Ω
  lin : 0 ≤ L-(1+η)*β-2*((1+η)*δ)*j
  disc : ( (L-(1+η)*β)^2 - ω₂*R - 4*((1+η)*δ)*(A-η*k) )^2 ≤
    16*((1+η)*δ)*ω₂*R*((A-η*k)-(L-(1+η)*β)*j+((1+η)*δ)*j^2)

variable {β δ Ω k R j A L y d η ω₂ : ℝ}

theorem Geometry.slope (h : Geometry β δ Ω k R j A L η ω₂) :
    ∃ t : ℝ, t^2 = ω₂*R ∧
      (L-(1+η)*β-t)^2 ≤ 4*((1+η)*δ)*(A-η*k-t*j) := by
  let t := Real.sqrt (ω₂*R)
  have ht : t^2 = ω₂*R := Real.sq_sqrt (mul_nonneg h.noise h.radius.le)
  refine ⟨t,ht,?_⟩
  let B := L-(1+η)*β
  let T := (1+η)*δ
  let F := A-η*k
  have hdisc : (B^2-ω₂*R-4*T*F)^2 ≤ 16*T*ω₂*R*(F-B*j+T*j^2) := h.disc
  have hs : (B^2 + t^2 - 4*T*F)^2 ≤ (2*t*(B-2*T*j))^2 := by
    rw [mul_pow (2*t), mul_pow, ht]
    linarith only [hdisc]
  have hp : 0 ≤ 2*t*(B-2*T*j) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h.lin
  have hh := (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg hp))
  change (B-t)^2 ≤ 4*T*(F-t*j)
  linarith only [hh]

theorem Geometry.nonneg (h : Geometry β δ Ω k R j A L η ω₂)
    (hd : 0 ≤ d) (y : ℝ) : 0 ≤ form β δ Ω k R j A L y d := by
  obtain ⟨t,ht,hs⟩ := h.slope
  have hT := mul_pos (show 0 < 1+η by linarith [h.start]) h.delta
  have hq : 0 ≤ A+f β δ y-L*y + η*(f β δ y-k) + t*(y-j) := by
    apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0:ℝ)<4) hT)).mp
    unfold f
    linarith only [hs,sq_nonneg (2*((1+η)*δ)*y-(L-(1+η)*β-t))]
  have hr : 0 ≤ R*(y-j)^2 - 2*t*d*(y-j) + ω₂*d^2 := by
    apply (mul_le_mul_iff_right₀ h.radius).mp
    linarith only [sq_nonneg (R*(y-j)-t*d),congrArg (· * d^2) ht]
  unfold form
  linarith only [mul_nonneg hd hq,hr,sq_nonneg (f β δ y-k-η*d),
    mul_le_mul_of_nonneg_right h.budget (sq_nonneg d)]

def lossDenom (R δ z : ℝ) := R-3*δ*z
def lossSlope (β δ j L : ℝ) := L-3/2*(β+2*δ*j)
def lossValue (A L β δ j : ℝ) := A+f β δ j-L*j

theorem shortfall {z : ℝ} (hδ : 0 < δ) (hr : 0 < lossDenom R δ z)
    (_hd : 0 ≤ d) (hd' : d ≤ z) (β Ω A L j y : ℝ) :
    -2 * lossValue A L β δ j * d -
      (lossSlope β δ j L ^ 2 / lossDenom R δ z - (3/4+Ω))*d^2 ≤
      form β δ Ω (f β δ j) R j A L y (-d) := by
  let r := lossDenom R δ z
  let l := lossSlope β δ j L
  have hq : -(l^2/r)*d^2 ≤ r*(y-j)^2 + 2*d*l*(y-j) := by
    have hpos : 0 < r := hr
    field_simp
    linarith only [sq_nonneg (r*(y-j)+d*l)]
  unfold form lossValue
  have hh := sq_nonneg (f β δ y-f β δ j+d/2)
  have hpos := mul_nonneg (mul_nonneg hδ.le (sub_nonneg.mpr hd')) (sq_nonneg (y-j))
  unfold r l lossSlope lossDenom at hq
  unfold lossSlope lossDenom f
  unfold f at hh
  linarith only [hq,hh,hpos]

end
end FixT.Quartic
