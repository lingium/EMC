module

public import FixT.TruncSmall
public import FixT.WeightedEstimate

/-! The truncation rows are instances of the finite quartic estimate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube FixT.Quartic
namespace FixT.Trunc.Weighted
noncomputable section

variable (W : Weighted)

def params : Params := ⟨W.g,W.C,W.α,W.β,W.γ,W.j,0,W.lam,0,0,1,0⟩

theorem radii :
    W.params.R₀ = W.R₀ ∧ W.params.R₁ = W.R₁ ∧ W.params.k = W.k := by
  simp [params,Params.R₀,Params.R₁,Params.k,R₀,R₁,k,f]

theorem identify (hc : W.c = (1+W.C)⁻¹) :
    W.params.h = W.H ∧ W.params.K = W.K ∧ W.params.m = W.h₀ ∧ W.params.M = W.M := by
  obtain ⟨hr,hr',hk⟩ := W.radii
  have he : W.params.h = W.H := by
    rw [Params.h,hr',hk,H,hc]
    simp only [params]
    ring
  have hm : W.params.m = W.h₀ := by
    rw [Params.m,he,h₀]
    simp [params]
  refine ⟨he,?_,hm,?_⟩
  · rw [Params.K,hr',hk,K]; simp [params]
  · rw [Params.M,hm,hr,M]

theorem valid (hc : W.c = (1+W.C)⁻¹) (hp : 0 < 1+W.C) (hd : W.geometry) :
    W.params.Valid := by
  obtain ⟨hr,hr',hk⟩ := W.radii
  have hm := (W.identify hc).2.2.1
  refine ⟨hp,le_rfl,⟨3/5,16/25,?_⟩,⟨3/5,16/25,?_⟩,?_⟩
  · rw [Params.lowGeometry,hr,hm]
    simpa only [Params.a₀, Params.l₀,Params.H,params,one_mul,zero_mul,add_zero,
      show W.C+(1-W.g)=W.C+1-W.g by ring] using hd.1
  · rw [Params.highGeometry,hk,hr']
    simpa only [Params.a₁,Params.l₁,Params.H,params,one_mul,zero_mul,add_zero,
      show W.C+1=1+W.C by ring] using hd.2
  rw [lossDenom,hr']
  simpa only [params,mul_zero,sub_zero] using hd.2.radius

def rowWeight (w : Weights) (i : ℕ) := if w i < 0 then W.r*w i else w i

theorem row_first (V : Edge) (w : Weights) :
    W.g * ∑ i ∈ V, W.rowWeight w i * w i =
      Trunc.variance W.g V w + (W.r-1)*negative W.g V w := by
  rw [Trunc.variance,negative,mul_left_comm (W.r-1),← mul_add, mul_sum (a := W.r-1),
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold rowWeight
  split
  · rw [min_eq_left (by linarith : w i ≤ 0)]; ring
  rw [min_eq_right (by linarith : 0 ≤ w i)]; ring

theorem row_second (V : Edge) (w : Weights) :
    W.g * ∑ i ∈ V, W.rowWeight w i ^ 2 =
      Trunc.variance W.g V w + (W.r^2-1)*negative W.g V w := by
  rw [Trunc.variance,negative,mul_left_comm (W.r^2-1),← mul_add, mul_sum (a := W.r^2-1),
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold rowWeight
  split
  · rw [min_eq_left (by linarith : w i ≤ 0)]; ring
  rw [min_eq_right (by linarith : 0 ≤ w i)]; ring

def functional (a low high μ m₂ v n pp pn : ℝ) :=
  let g := W.g
  let σ := v+(W.r^2-1)*n
  let τ := v+(W.r-1)*n
  W.α^2*low+W.K*high+W.M*a+(2*W.α+g*(1-g)*W.C)*(-μ/g) +
    (1+g*(1-g)-g^3)*v+g^3*m₂+(g⁻¹^2-(1-g)-g^3)*μ^2 +
    (2*W.β-W.lam*W.C+W.H)*τ+
    (W.β^2+2*W.γ*(W.α+g*W.C-(1-g^2)*μ/g))*σ +
    3*W.γ^2*σ^2+pp*(v-n)+pn*n

/-- Substitution of the normalized scalar moments after passage to the limit. -/
theorem functional_eq (hg : 0 < W.g) (a v n pp pn : ℝ) :
    W.functional a (W.b*(1-a)) ((1-W.b)*(1-a)) (W.eps*(1-a)) (W.V*(1-a)) v n pp pn =
    W.value a v n pp pn W.M := by
  unfold functional value E ρ₀ eps
  dsimp only
  have h₁ : -(W.g*W.ρ*(1-a))/W.g = -W.ρ*(1-a) := by field_simp
  have h₂ : (1-W.g^2)*(W.g*W.ρ*(1-a))/W.g = (1-W.g^2)*W.ρ*(1-a) := by field_simp
  rw [h₁,h₂]
  have h₃ : W.g⁻¹^2*(W.g*W.ρ*(1-a))^2 = W.ρ^2*(1-a)^2 := by field_simp
  linarith only [h₃]

variable {V : Edge} {s : ℕ} {T : Table}

def modes (s : ℕ) (T : Table) (V : Edge) := Cube.slope (p (s+1)) V (T.J s)

theorem extra_zero (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T) :
    bern (p (s+1)) V (W.params.extra T s V) = 0 := by
  refine Eq.trans (bern_congr ?_) (bern_const ..)
  intro A ha
  by_cases hk : T.K A
  · have hz := z_nonneg hs hu h.legal h.nested ha (h.nested A ha hk)
    simp [Params.extra,Params.penalty,params,max_eq_left (show -T.Z s V A ≤ 0 by linarith)]
  rw [Params.extra,flag_not _ hk,zero_mul]

/-- A single undivided cost estimate suffices. This allows the affine
majorants to retain the sum of the positive cubes. -/
theorem finite_weighted (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hg : W.g = p s) (hc : W.c = (1+W.C)⁻¹) (hC : W.C = odds s) (hd : W.geometry)
    (pp pn : ℝ)
    (hprice : let w := modes s T V
      W.g * ∑ i ∈ V, W.params.coord T s V (W.rowWeight w) i ≤
        pp*(Trunc.variance W.g V w-negative W.g V w)+pn*negative W.g V w) :
    0 ≤ W.functional (prob (s+1) V T.middleRow) (prob (s+1) V T.zero)
      (prob (s+1) V T.K) (T.meanJ s V) (T.secondMoment s V) (T.linearEnergy s V)
      (negative W.g V (modes s T V)) pp pn := by
  have hpc : 0 < 1+W.C := by rw [hC]; exact (LogComparison.group_pos hs).1
  have hpg : 0 < W.g := by rw [hg]; exact (probs hs).1
  let w := modes s T V
  let u := W.rowWeight w
  have he := Params.weighted_expectation hs hu h (W.valid hc hpc hd) hg hC u
  rw [W.extra_zero hs hu h,add_zero] at he
  obtain ⟨hz,hz',hgz,_⟩ := conditional_bias hs
  have hv : T.linearEnergy s V = Trunc.variance W.g V w := by
    rw [Table.linearEnergy,energy_sum hz hz' hgz,Trunc.variance,hg]
    rfl
  have h₁ : W.g*(∑ i ∈ V, u i * Cube.slope (p (s+1)) V (T.J s) i) =
      T.linearEnergy s V + (W.r-1)*negative W.g V w := by rw [hv];exact W.row_first V w
  have h₂ : W.g*(∑ i ∈ V, u i^2) =
      T.linearEnergy s V + (W.r^2-1)*negative W.g V w := by rw [hv];exact W.row_second V w
  have h₃ : ∑ i ∈ V, u i^2 = (T.linearEnergy s V + (W.r^2-1)*negative W.g V w)/W.g :=
    (eq_div_iff hpg.ne').mpr ((mul_comm ..).trans h₂)
  obtain ⟨hh,hk,_,hm⟩ := W.identify hc
  simp only [Params.base,Params.remaining,Params.adjustment,show W.params.g = W.g by rfl,
    show W.params.Ω = 0 by rfl,show W.params.κ = 0 by rfl,
    zero_mul,mul_zero,add_zero,one_mul,sub_zero,h₁,h₂,hh,hk,hm] at he
  rw [h₃] at he
  dsimp only at hprice
  unfold functional
  simp only [show W.params.β = W.β by rfl,show W.params.α = W.α by rfl,
    show W.params.lambda = W.lam by rfl,show W.params.C = W.C by rfl,
    show W.params.δ = W.γ by rfl] at he
  unfold u w at *
  rw [hv] at he ⊢
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,hprice]

end
end FixT.Trunc.Weighted
