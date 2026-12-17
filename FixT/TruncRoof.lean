module

public import FixT.TruncSmallAngle

/-! Conversion of the angular upper bound into the affine roof of the
high-variance comparison. -/

@[expose] public section
open Real LargeKT
namespace FixT.Trunc
noncomputable section

def headGap (s : ℕ) (n : ℝ) :=
  smallκ s*n*(1-p s+22/10*(1-smallκ s*n))

structure Roof where
  c : ℝ
  a : ℝ
  n : ℝ
  an : ℝ
  nn : ℝ

def roofCoeffs (s : ℕ) : Roof :=
  let F := plane s
  let k := tilt s true - F.B
  let j := fee s true + k/mu s
  ⟨intercept s true 0-F.A+k*y₀ s,
    10*(intercept s true (1/10)-intercept s true 0)-996/1000*k,
    j*coeff₀ s - F.D*smallκ s*(1-p s+22/10),
    j*coeff₁ s, F.D*(22/10)*(smallκ s)^2⟩

def roofCheck (s : ℕ) : Prop :=
  let D := roofCoeffs s
  (plane s).g = p s ∧ (angle s true).r = (plane s).r ∧ 0 < (plane s).D ∧
  (plane s).B < tilt s true ∧ 0 < D.a ∧ 0 < D.a + D.an*smallN s ∧
  positiveQuad (-(D.c+D.a*smallA s)) (-(D.n-D.a*smallD s+D.an*smallA s))
    (-(D.nn-D.an*smallD s)) (smallN s)

variable {s : ℕ} {a y n L z : ℝ}

set_option maxHeartbeats 5000000 in
theorem roof_checks (hs : 3 ≤ s) (hs' : s ≤ 6) : roofCheck s := by
  rcases (show s=3 ∨ s=4 ∨ s=5 ∨ s=6 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [roofCheck,roofCoeffs,positiveQuad,smallκ,smallD,smallA,smallN,intercept,
      angular,correction,angle,rotation,highRotation,plane,Rotation.angle,
      fee,tilt,Angle.bound,Angle.intercept,Angle.bias,Angle.reserve,
      Angle.h,Angle.d,Angle.cut,Angle.α,Angle.coefficient,Angle.slope,
      smallW,Weighted.E,Weighted.V,Weighted.eps,coeff₀,coeff₁,mu,y₀,chiMax,
      unit,rho,baseMass,odds,p,x,q,max_def]

theorem roof_control (hs : 3 ≤ s) (hs' : s ≤ 6) (h : Initial s a y n L)
    (hn : n ≤ smallN s) (hj : a+smallD s*n ≤ smallA s)
    (hz : headGap s n ≤ 1-p s-y+3*z) : ceiling s true a n y ≤ (plane s).roof y z := by
  let F := plane s
  let D := roofCoeffs s
  obtain ⟨hg,_,hd,hk,h₁,h₂,hq⟩ := roof_checks hs hs'
  have he : 0 ≤ D.a+D.an*n := by
    rcases le_total 0 D.an with hu|hu
    · exact add_nonneg h₁.le (mul_nonneg hu h.neg)
    · exact h₂.le.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left hn hu))
  have hbound : D.c+D.a*a+D.n*n+D.an*a*n+D.nn*n^2 ≤ 0 := by
    have h₀ := hq.eval h.neg hn
    unfold D at *
    linarith only [h₀,mul_le_mul_of_nonneg_left hj he]
  let k := tilt s true-F.B
  have hkp : 0 ≤ k := sub_nonneg.mpr hk.le
  have hm := (small_basics hs hs').1
  have hroof := h.roof hm
  have hy : y ≤ y₀ s-996/1000*a+envelope s a n/mu s := by
    linarith only [hroof,div_le_div_of_nonneg_right h.mixed hm.2.1.le]
  have h₃ : D.c+D.a*a+D.n*n+D.an*a*n+D.nn*n^2 =
      intercept s true 0 + 10*a*(intercept s true (1/10)-intercept s true 0) - F.A +
      k*(y₀ s-996/1000*a+envelope s a n/mu s) + fee s true*envelope s a n -
      F.D*headGap s n := by
    unfold D roofCoeffs envelope k F headGap
    dsimp only
    ring
  rw [h₃] at hbound
  have h₄ := mul_le_mul_of_nonneg_left hy hkp
  unfold k F at hbound h₄
  rw [ceiling,Plane.roof,hg]
  linarith only [hbound,h₄,mul_le_mul_of_nonneg_left hz hd.le,
    intercept_secant hs hs' true h.middle h.small]

theorem high_inconsistent (hs : 3 ≤ s) (hs' : s ≤ 6) (h : Initial s a y n L)
    (hy : 72/100 ≤ y) (hn : n ≤ smallN s) (hj : a+smallD s*n ≤ smallA s)
    (hz : headGap s n ≤ 1-p s-y+3*z) (hz₀ : 0 ≤ z) (hz₁ : z ≤ (plane s).top)
    {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ (plane s).τ z)
    (hcomparison : let F := plane s
      (F.base y z + rate F.g (1/3) F.γ (F.R y z)*τ)*exp (-(F.γ*(y+2*z)+τ)) ≤
        angular s (angle s true) a L y) : False := by
  let F := plane s
  have hb := (small_basics hs hs').1
  have hy' := h.fine hb hn
  have htop : F.bottom y ≤ z := by
    rw [Plane.bottom,show F.g = p s from (roof_checks hs hs').1]
    have hκ := hb.2.2.2.2.2.2.2.2.2.2.2.1
    have hcap := (small_checks hs hs' true).2.2.2.2.2.2.2.2.1
    have hu := (small_checks hs hs' true).1.2.1
    have hw : 0 < 1-smallκ s*smallN s := pos_of_mul_pos_right hcap hu.le
    have hG : 0 ≤ headGap s n := by
      have h₁ : 0 ≤ 1-smallκ s*n := by
        linarith only [hw,mul_le_mul_of_nonneg_left hn hκ.le]
      have h₂ : 0 ≤ 1-p s := by linarith [(probs hs).2.2,(probs hs).2.1]
      exact mul_nonneg (mul_nonneg hκ.le h.neg) (add_nonneg h₂ (by positivity))
    linarith
  have hi : F.inside y z := ⟨hy,hy'.le,htop,hz₁⟩
  exact (F.comparison (plane_constants hs hs') (plane_checks hs hs') hi hz₀ ht ht').not_ge
    (hcomparison.trans ((angular_le hs hs' true h).trans (roof_control hs hs' h hn hj hz)))

end
end FixT.Trunc
