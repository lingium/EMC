module

public import FixT.TruncMaxLimit

/-! Passing the moving angular shift and the normalized spectral remainder
to their limits on the selected chain. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube FixT.Trunc
namespace FixT.Trunc
noncomputable section

variable {s : ℕ}

def shifted (P : Angle) (k a : ℝ) : Angle := {P with τ := k*a}

def angleCost (P : Angle) (s : ℕ) (k a μ R L y : ℝ) :=
  let U := Trunc.unit s
  let c := 1-x s
  let g := p s
  let A := shifted P k a
  A.bound g (c*U) c (c*(1-μ)) (U⁻¹*μ/g) R L (A.expense g c U k a) y

theorem angle_continuous (P : Angle) (s : ℕ) (k : ℝ) :
    Continuous (fun w : ℝ × ℝ × ℝ × ℝ × ℝ =>
      angleCost P s k w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) := by
  simp only [angleCost,Angle.bound,Angle.expense,Angle.reserve,Angle.intercept,Angle.coefficient,
    Angle.bias,Angle.slope,Angle.loss,Angle.d,Angle.cut,Angle.h,Angle.α,shiftCost,shifted]
  by_cases hk : k = 0
  · simp only [ite_eq_left hk]
    fun_prop
  simp only [ite_eq_right hk]
  fun_prop

theorem cost_eq (hs : 3 ≤ s) (P : Angle) (k a L y : ℝ) (hτ : P.τ = k*a) :
    angleCost P s k a (p s*rho s*(1-a)) (correction s a) L y = limitUpper s P a L y k := by
  have hg := (probs hs).1
  have he : shifted P k a = P := by rw [shifted,← hτ]
  have hμ : (Trunc.unit s)⁻¹*(p s*rho s*(1-a))/p s = rho s*(1-a)/Trunc.unit s := by
    field_simp
  rw [angleCost,he,hμ];rfl

end
end FixT.Trunc

namespace FixT.Chain
noncomputable section
variable {s : ℕ} (b : Chain s)

def midAt (n : ℕ) := prob (s+1) (b.V n) (b.T n).middleRow
def remAt (n : ℕ) := Trunc.rest (b.T n) s (b.V n) (Trunc.unit s)
def momAt (r : ℝ) (n : ℕ) := moment (p (s+1)) (p s) (b.V n) (b.normSlope n) r
def upperAt (P : Angle) (k : ℝ) (n : ℕ) :=
  angleCost P s k (b.midAt n) ((b.T n).meanJ s (b.V n)) (b.remAt n) (b.LAt n)
    (Trunc.variance (p s) (b.V n) (b.normSlope n))

theorem rem_limit (hs : 3 ≤ s) : Converges b.remAt (correction s b.a) := by
  let g := p s
  let f := fun x : ℝ × ℝ => (Trunc.unit s)⁻¹^2 * (g^3*x.2 +
    (g⁻¹^2-(1-g)-g^3)*x.1^2 - (1-g)*odds s*x.1)
  have hcont : Continuous f := by unfold f; fun_prop
  have hh := hcont.continuousAt.tendsto.comp ((b.mean_limit hs).prodMk_nhds b.second_limit)
  have he : f (g*rho s*b.ell,secondParam s*b.ell) = correction s b.a := by
    have hg : 0 < p s := (probs hs).1
    have hm := (C_param hs).1
    simp only [f,hm,g,ell,correction,Weighted.V,Weighted.E,Weighted.eps,smallW,inv_pow]
    have hc : (p s ^ 2)⁻¹ * (p s*rho s*(1-b.a))^2 = (rho s*(1-b.a))^2 := by field_simp
    rw [div_eq_inv_mul]
    congr 1
    linarith only [hc]
  rw [← he]
  exact hh

theorem upper_limit (hs : 3 ≤ s) (P : Angle) (k : ℝ) (hτ : P.τ = k*b.a) :
    Converges (b.upperAt P k) (limitUpper s P b.a b.L b.y k) := by
  rw [← cost_eq hs P k _ _ _ hτ]
  have hh := (angle_continuous P s k).continuousAt.tendsto.comp
    (b.middle_limit.prodMk_nhds ((b.mean_limit hs).prodMk_nhds ((b.rem_limit hs).prodMk_nhds
      ((b.L_limit hs).prodMk_nhds (b.y_limit hs)))))
  unfold upperAt midAt
  simpa only [Converges,Function.comp_def,ell] using hh

theorem actual_angular (hs : 3 ≤ s) (hu : Upper s) (P : Angle) (k : ℝ)
    (hp : P.Valid) (hh : 0 ≤ P.h) (hk : 0 ≤ k)
    (hl : P.linZ = p s*(1-p s)/((1-x s)*Trunc.unit s))
    (hc : 0 < k → P.m/P.l ≤ P.r ∧ 0 < ridge (p s)-k*Trunc.unit s) (n : ℕ) :
    b.momAt P.r n ≤ b.upperAt P k n := by
  let A := shifted P k (b.midAt n)
  have hv : A.Valid := ⟨hp.s_pos,hp.l_pos,hp.η_nonneg,hp.ω_nonneg,hp.circle,
    mul_nonneg hk (prob_bounds (by omega : 3 ≤ s+1) _ _).1⟩
  have he := Angle.finite_upper hs hu (b.standard n) (unit_pos hs) hv hk rfl hl hc
  refine he.trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b.mixed_at hs hu n)
    (mul_nonneg (mul_nonneg (by norm_num) hh) (c_pos hs).le))

theorem few_angular (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s) (e : Bool) :
    ∀ f : ℕ → ℝ, ∀ l : ℝ, Converges f l →
      (∀ᶠ n in along, f n ≤ b.momAt (angle s e).r n) →
      l ≤ angular s (angle s e) b.a b.L b.y := by
  intro f l h hl
  let P := angle s e
  have hτ : P.τ = 0*b.a := (zero_mul _).symm
  obtain ⟨hv,hf,_⟩ := angle_checks hs hs' e
  have hh : 0 ≤ P.h := by
    unfold fee at hf
    have h₁ := pos_of_mul_pos_left hf (c_pos hs).le
    exact (pos_of_mul_pos_right h₁ (by norm_num)).le
  have h₂ : l ≤ limitUpper s P b.a b.L b.y 0 :=
    le_of_tendsto_of_tendsto h (b.upper_limit hs P 0 hτ)
      (hl.mono fun n hn => hn.trans (b.actual_angular hs hu P 0 hv hh le_rfl rfl
        (fun hp => (lt_irrefl _ hp).elim) n))
  simpa only [limitUpper,Angle.expense,ite_true,angular] using h₂

end
end FixT.Chain
