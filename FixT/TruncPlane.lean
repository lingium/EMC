module

public import FixT.TruncEdge

/-! The high variance comparison for four through seven colours is a
cubic minus an affine factor times an exponential on a quadrilateral. -/

@[expose] public section
open Set Real
namespace FixT.Trunc
noncomputable section

structure Plane where
  g : ℝ
  r : ℝ
  γ : ℝ
  A : ℝ
  B : ℝ
  D : ℝ

namespace Plane
variable (F : Plane)

def cubicCap := 342/1000 - 3/8*F.g
def top := 4/3*F.cubicCap
def bottom (y : ℝ) := (y-1+F.g)/3

def inside (y z : ℝ) : Prop := 72/100 ≤ y ∧ y ≤ 1021/1000 ∧ F.bottom y ≤ z ∧ z ≤ F.top

def a := tangentA F.g (2/3)
def b := tangentB F.g (2/3)
def τ₀ := (4/3)^2*F.b*F.top
def τ₁ := (a0 (1/3) F.γ+(4/3)^2*(F.a-F.b-F.γ))*3 - (4/3)^2*F.b
def τ (z : ℝ) := F.τ₀ + F.τ₁*z

def L₂ := (1/3)^2/(a0 (1/3) F.γ+a1 (1/3) F.γ)
def L₁ := (2*(4/3)*F.g)/(a0 (1/3) F.γ+a1 (1/3) F.γ)
def L₀ := (-F.g*(2+F.g))/(a0 (1/3) F.γ+a1 (1/3) F.γ)
def L (R : ℝ) := F.L₀ + F.L₁*R + F.L₂*R^2
def R (y z : ℝ) := F.r+y+z
def base (y z : ℝ) := floorNum F.g (F.R y z) y z
def polynomial (y z : ℝ) := F.base y z + F.L (F.R y z)*F.τ z
def power (y z : ℝ) := F.γ*(y+2*z)+F.τ z
def roof (y z : ℝ) := F.A+F.B*y+F.D*(1-F.g-y+3*z)
def gap (y z : ℝ) := F.polynomial y z - exp (F.power y z)*F.roof y z

theorem tau_cap (z : ℝ) : F.τ z = capCost (1/3) F.γ F.a F.b z F.cubicCap := by
  unfold τ τ₀ τ₁ top capCost
  ring

theorem rate_eq (R : ℝ) : F.L R = rate F.g (1/3) F.γ R := by
  unfold L L₀ L₁ L₂ rate
  ring

def line (y z dy dz : ℝ) : Gap :=
  let R := F.R y z
  let u := R-(1+F.g)
  let d := dy+dz
  let L' := (F.L₁+2*F.L₂*R)*d
  let L'' := F.L₂*d^2
  let c := F.τ₁*dz
  ⟨F.polynomial y z,
   2*R*d+dy*u^2+2*y*u*d+2*dz*R*u+2*z*d*(R+u)+L'*F.τ z+F.L R*c,
   d^2+2*dy*u*d+y*d^2+2*dz*d*(R+u)+2*z*d^2+L''*F.τ z+L'*c,
   dy*d^2+2*dz*d^2+L''*c,
   F.power y z, F.γ*(dy+2*dz)+c,F.roof y z,F.B*dy+F.D*(-dy+3*dz)⟩

theorem line_val (y z dy dz t : ℝ) :
    (F.line y z dy dz).val t = F.gap (y+dy*t) (z+dz*t) := by
  unfold line Gap.val gap polynomial base floorNum
  dsimp only
  congr 1
  · unfold L R τ
    ring
  congr 1
  · congr 1
    unfold power τ
    ring
  unfold roof
  ring

def slopeP := F.γ*(-1+2*(1/3))+F.τ₁*(1/3)
def slopeU := F.B*(-1)+F.D*(-(-1)+3*(1/3))
def curvature := F.slopeP^2*(F.A+72/100*F.B) + 2*F.slopeP*F.slopeU
def check (y z : ℝ) : Prop :=
  3/10 < F.power y z ∧ F.A+72/100*F.B ≤ F.roof y z ∧
    2*(F.line y z (-1) (1/3)).p₂ < 366/100*(F.power y z-3/10)*F.curvature

def lineSafe (y z Y Z : ℝ) := (F.line y z (Y-y) (Z-z)).safe

def checks : Prop :=
  0 < F.curvature ∧ F.bottom (1021/1000) < F.top ∧
    F.check (72/100) (F.bottom (72/100)) ∧ F.check (72/100) F.top ∧
    F.check (1021/1000) (F.bottom (1021/1000)) ∧ F.check (1021/1000) F.top ∧
    F.lineSafe (72/100) (F.bottom (72/100)) (72/100) F.top ∧
    F.lineSafe (1021/1000) (F.bottom (1021/1000)) (72/100) (F.bottom (72/100)) ∧
    F.lineSafe (72/100) F.top (1021/1000) F.top ∧
    F.lineSafe (1021/1000) (F.bottom (1021/1000)) (1021/1000) F.top

private theorem check_convex {y z Y Z : ℝ} (h : F.check y z) (h' : F.check Y Z)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    F.check ((1-u)*y+u*Y) ((1-u)*z+u*Z) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨h₄,h₅,h₆⟩ := h'
  have hh {f f' g g' : ℝ} (hf : f < f') (hg : g < g') :
      (1-u)*f+u*g < (1-u)*f'+u*g' := by
    rcases hu.eq_or_lt with he|he
    · simpa [← he]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hf.le (sub_nonneg.mpr hu'))
      (mul_lt_mul_of_pos_left hg he)
  have h₇ := hh h₁ h₄
  have h₈ := add_le_add (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu'))
    (mul_le_mul_of_nonneg_left h₅ hu)
  have h₉ := hh h₃ h₆
  unfold check
  simp only [line,R,τ,power,roof] at h₇ h₈ h₉ ⊢
  exact ⟨by linarith only [h₇],by linarith only [h₈],by linarith only [h₉]⟩

private theorem blend {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ x = (1-u)*a+u*b := by
  rcases (ha.trans hb).eq_or_lt with he|he
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have hp := sub_pos.mpr he
  exact ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr ha) hp.le,
    (div_le_one hp).mpr (by linarith),by field_simp;ring⟩

variable {y z : ℝ}

theorem interior (hc : F.checks) (hy : F.inside y z) : F.check y z := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄,_⟩ := hc
  obtain ⟨u,hu,hu',he⟩ := blend hy.1 hy.2.1
  obtain ⟨v,hv,hv',he'⟩ := blend hy.2.2.1 hy.2.2.2
  have hl : F.check y (F.bottom y) := by
    have h := F.check_convex h₁ h₃ hu hu'
    rw [← he] at h
    convert h using 1
    unfold bottom;rw [he];ring
  have hr : F.check y F.top := by
    have h := F.check_convex h₂ h₄ hu hu'
    rwa [← he,show (1-u)*F.top+u*F.top=F.top by ring] at h
  simpa only [show (1-v)*y+v*y=y by ring,← he'] using F.check_convex hl hr hv hv'

private theorem on_line {Y Z : ℝ} (h : F.lineSafe y z Y Z) {t : ℝ}
    (ht : t ∈ Icc 0 1) : 0 < F.gap ((1-t)*y+t*Y) ((1-t)*z+t*Z) := by
  have hh := Gap.positive _ h ht
  rwa [line_val,show y+(Y-y)*t=(1-t)*y+t*Y by ring,
    show z+(Z-z)*t=(1-t)*z+t*Z by ring] at hh

theorem boundary (hc : F.checks) (hy : F.inside y z)
    (he : y = 72/100 ∨ y = 1021/1000 ∨ z = F.bottom y ∨ z = F.top) : 0 < F.gap y z := by
  obtain ⟨_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := hc
  obtain ⟨u,hu,hu',h⟩ := blend hy.1 hy.2.1
  obtain ⟨v,hv,hv',h'⟩ := blend hy.2.2.1 hy.2.2.2
  rcases he with he|he|he|he
  · subst he
    simpa only [show (1-v)*(72/100)+v*(72/100)=72/100 by ring,← h'] using
      F.on_line h₁ ⟨hv,hv'⟩
  · subst he
    simpa only [show (1-v)*(1021/1000)+v*(1021/1000)=1021/1000 by ring,← h'] using
      F.on_line h₄ ⟨hv,hv'⟩
  · subst he
    have hh := F.on_line h₂ (t := 1-u) ⟨by linarith,by linarith⟩
    rw [h]
    convert hh using 2
    · ring
    · unfold bottom;ring
  · subst he
    simpa only [← h,show (1-u)*F.top+u*F.top=F.top by ring] using F.on_line h₃ ⟨hu,hu'⟩

private theorem exp_tangent {a : ℝ} (ha : 3/10 < a) :
    366/100*(a-3/10) ≤ exp a := by
  have he : 366/100 ≤ exp (13/10) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 13/10) 9)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  calc
    _ ≤ exp (13/10)*(a-13/10+1) := by
      rw [show a-13/10+1 = a-3/10 by ring]
      exact mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ha.le)
    _ ≤ exp (13/10)*exp (a-13/10) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add,add_sub_cancel]

theorem line_second (hc : F.checks) {u : ℝ} (hu : F.inside (y-u) (z+u/3)) :
    (F.line y z (-1) (1/3)).second u ≤ 0 := by
  obtain ⟨hp,hr,hh⟩ := F.interior hc hu
  let G := F.line y z (-1) (1/3)
  have h₁ : 2*G.p₂+6*G.p₃*u = 2*(F.line (y-u) (z+u/3) (-1) (1/3)).p₂ := by
    simp only [G,line,R,τ]
    ring
  have h₂ : G.a+G.b*u = F.power (y-u) (z+u/3) := by simp only [G,line,power,τ];ring
  have h₃ : G.u+G.v*u = F.roof (y-u) (z+u/3) := by simp only [G,line,roof];ring
  have hl : F.curvature ≤ G.b^2*(G.u+G.v*u)+2*G.b*G.v := by
    rw [h₃]
    exact add_le_add (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) le_rfl
  change 2*G.p₂+6*G.p₃*u-exp (G.a+G.b*u)*(G.b^2*(G.u+G.v*u)+2*G.b*G.v) ≤ 0
  rw [h₁,h₂,sub_nonpos]
  exact hh.le.trans (mul_le_mul (exp_tangent hp) hl hc.1.le (exp_pos _).le)

theorem positive (hc : F.checks) (hy : F.inside y z) : 0 < F.gap y z := by
  let L := max (y-1021/1000) ((y-1+F.g-3*z)/2)
  let H := min (y-72/100) (3*(F.top-z))
  have ht (u : ℝ) : u ∈ Icc L H ↔ F.inside (y-u) (z+u/3) := by
    simp only [mem_Icc,L,H,max_le_iff,le_min_iff,inside,bottom]
    constructor
    · rintro ⟨⟨_,_⟩,_,_⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · rintro ⟨_,_,_,_⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have h₀ : (0:ℝ) ∈ Icc L H := (ht 0).mpr (by simpa)
  let G := F.line y z (-1) (1/3)
  have hval (t : ℝ) : G.val t = F.gap (y-t) (z+t/3) := by
    unfold G
    rw [line_val]
    congr 1 <;> ring
  have hL : 0 < G.val L := by
    rw [hval]
    apply F.boundary hc ((ht _).mp (left_mem_Icc.mpr (h₀.1.trans h₀.2)))
    unfold L bottom
    rcases max_choice (y-1021/1000) ((y-1+F.g-3*z)/2) with he|he <;> rw [he]
    · exact .inr (.inl (by ring))
    · exact .inr (.inr (.inl (by ring)))
  have hH : 0 < G.val H := by
    rw [hval]
    apply F.boundary hc ((ht _).mp (right_mem_Icc.mpr (h₀.1.trans h₀.2)))
    unfold H
    rcases min_choice (y-72/100) (3*(F.top-z)) with he|he <;> rw [he]
    · exact .inl (by ring)
    · exact .inr (.inr (.inr (by ring)))
  have hh := above_endpoints (fun t _ => G.deriv_val t) (fun t _ => G.deriv_first t)
    (fun t ht' => F.line_second hc ((ht t).mp ht')) h₀
  simpa only [hval,sub_zero,zero_div,add_zero] using (lt_min hL hH).trans_le hh

end Plane
end
end FixT.Trunc
