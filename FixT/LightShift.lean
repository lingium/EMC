module

public import FixT.LightLoss

/-! The extra quadratic term is bounded with the tangent at v+a d.
This keeps the variance dependence affine after adding the fourth moment. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology
namespace FixT.Light
noncomputable section
variable {s : ℕ} {T : Table} {V : Edge} {b : Chain s}

theorem one_shift (hs : 3 ≤ s) (T : Table) (V : Edge) :
    let W := input s
    let Y := T.Y s V
    W.params.shift s V T 1 W.t =
    W.κ * bern (p (s+1)) V (fun A =>
      (W.C+T.J s A)*Y A^2 + 2*W.t*(Y A*T.mid A)) := by
  have hr : T.reweight s V 1 = T.w s V := by
    funext i; unfold Table.reweight scaleSlope; split <;> simp
  have hy : lin (p s) V (T.w s V) = T.Y s V := by
    obtain ⟨hz,hz',he,_⟩ := conditional_bias hs
    exact (first_eq_lin hz hz' he V _).symm
  dsimp only [Quartic.Params.shift, Quartic.Params.adjustment]
  rw [hr,hy,bern_add,bern_mul]
  simp only [pair]
  have he : bern (p (s+1)) V (fun A => T.Y s V A ^ 2 * ((input s).params.C+T.J s A)) =
      bern (p (s+1)) V (fun A => ((input s).C+T.J s A)*T.Y s V A ^ 2) :=
    bern_congr fun _ _ => mul_comm ..
  rw [he,show (input s).params.κ = (input s).κ from rfl]
  ring

private theorem bound_at {C J M : ℝ} (hj : J ≤ 1) (hm : M = 0 ∨ M = 1 ∧ J = 0)
    (t d y : ℝ) :
    (C+J)*y^2+2*d*(y*M) ≤ (1+C)*y^2+(d^2-2*t*d)*M+
      2*t*(y-y*J)+t^2*(1-J) := by
  have h := mul_nonneg (sub_nonneg.mpr hj) (sq_nonneg (y-d*M+t))
  rcases hm with h₁|⟨h₁,h₂⟩
  · subst M; linarith only [h]
  subst M J; linarith only [h]

def adjust (s : ℕ) (t a v μ : ℝ) :=
  let W := input s
  W.κ * ((1+W.C)*v+(W.t^2-2*t*W.t)*a+2*t*(0-v)+t^2*(1-μ))

theorem shift_bound (hs : 3 ≤ s) (T : Table) (V : Edge) (t : ℝ) :
    let W := input s
    W.params.shift s V T 1 W.t ≤ adjust s t (prob (s+1) V T.middleRow)
      (T.linearEnergy s V) (T.meanJ s V) := by
  let W := input s
  let z := p (s+1)
  let Y := T.Y s V
  obtain ⟨hz,hz',_,_⟩ := conditional_bias hs
  have hk : 0 ≤ W.κ := by unfold Data.κ; positivity
  dsimp only [adjust]
  rw [one_shift hs]
  apply mul_le_mul_of_nonneg_left _ hk
  have h : bern z V (fun A => (W.C+T.J s A)*Y A^2+2*W.t*(Y A*T.mid A)) ≤
      bern z V (fun A => (1+W.C)*Y A^2+(W.t^2-2*t*W.t)*T.mid A+
        2*t*(Y A-Y A*T.J s A)+t^2*(1-T.J s A)) := by
    apply bern_le hz.le hz'.le
    intro A _
    apply bound_at
    · exact (sub_le_self _ (mul_nonneg (odds_pos hs).le (flag_nonneg _))).trans (flag_le_one _)
    by_cases hm : T.middleRow A
    · exact .inr ⟨flag_of _ hm,by simp [Table.J,Table.zero,flag,hm.1,hm.2]⟩
    exact .inl (flag_not _ hm)
  have h₀ : bern z V Y = 0 := first_zero hz hz' .. 
  have h₁ : bern z V (fun A => Y A*T.J s A) = T.linearEnergy s V := first_inner hz hz' ..
  have h₂ : bern z V (fun A => Y A^2) = T.linearEnergy s V := by
    simp only [sq]; rfl
  conv at h => rhs; rw [bern_add,bern_add,bern_add,bern_mul,bern_mul,bern_mul,bern_mul,bern_sub,bern_sub,bern_one,h₀,h₁,h₂]
  exact h

def allowance (s : ℕ) (a v μ : ℝ) :=
  let W := input s
  W.κ * ((1+W.C)*v + W.t^2*a - (v+a*W.t)^2 - μ*(v+a*W.t)^2)

theorem shift_limit (hs : 3 ≤ s) (b : Chain s) :
    let W := input s
    AtMost (fun n => W.params.shift s (b.V n) (b.T n) 1 W.t)
      (allowance s b.a b.v (p s*rho s*b.ell)) := by
  let W := input s
  let t := b.v+b.a*W.t
  have hv := b.v_limit hs
  have hh := (((((hv.const_mul (1+W.C)).add (b.middle_limit.const_mul (W.t^2-2*t*W.t))).add
    ((hv.const_sub 0).const_mul (2*t))).add (((b.mean_limit hs).const_sub 1).const_mul (t^2))).const_mul W.κ)
  refine atMost_of_limit hh (le_of_eq ?_) (Eventually.of_forall fun n =>
    shift_bound hs (b.T n) (b.V n) t)
  unfold allowance t W
  ring

end
end FixT.Light
