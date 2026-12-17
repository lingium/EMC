module

public import FixT.LightFour
public import FixT.WeightedEstimate

/-! Converting the scaled polynomial data to the parameters in the quartic. -/

@[expose] public section
namespace FixT.Light
noncomputable section
namespace Data

variable (W : Data)

def params : Quartic.Params where
  g := W.g
  C := W.C
  α := W.α
  β := W.β
  δ := W.δ
  j := W.j
  Ω := W.O/W.l
  lambda := W.lam
  z₀ := W.Z
  sM := -2*W.κ*W.t
  θ := 4/5
  κ := W.κ

structure Good : Prop where
  g_pos : 0 < W.g
  g_le : W.g ≤ 1/3
  C_pos : 0 < W.C
  inv : W.c = 1/(1+W.C)
  geom : W.geometry
  pr : W.prices
  corners : W.corners

theorem high_radius (hl : 0 < W.l) : W.l*W.params.R₁ = W.R₁ := by
  have h : W.l*(W.O/W.l) = W.O := mul_div_cancel₀ _ hl.ne'
  change W.l*(2*W.δ*(W.α+W.Z+W.g*(1+W.C)+W.k)+W.O/W.l*W.A^2+W.κ*(1+W.C)) = _
  unfold R₁ v₁ R
  linarith only [congrArg (· * W.A^2) h]

theorem low_radius (hl : 0 < W.l) : W.l*W.params.R₀ = W.R₀ := by
  have h : W.l*(W.O/W.l) = W.O := mul_div_cancel₀ _ hl.ne'
  change W.l*(2*W.δ*(W.α+W.g*W.C)+W.O/W.l*W.A^2+W.κ*W.C) = _
  unfold R₀ v₀
  linarith only [congrArg (· * W.A^2) h]

theorem cancel : W.Z+W.H-W.A*W.j = W.l*W.φ := by
  unfold Z H j l φ
  ring

theorem h_eq (hl : 0 < W.l) (hc : W.c = 1/(1+W.C)) : W.params.h = W.h := by
  have h₁ : (W.O/W.l)*(W.Z+W.H-W.A*W.j) = W.O*W.φ := by
    rw [cancel]; field_simp
  have h₂ : W.params.R₁ = W.v₁+W.O/W.l*W.A^2 := by
    change 2*W.δ*(W.α+W.Z+W.g*(1+W.C)+W.k)+W.O/W.l*W.A^2+W.κ*(1+W.C) = _
    unfold v₁ R; ring
  rw [Quartic.Params.h,h₂]
  change W.lam*W.Z-2/(1+W.C)*((W.α+W.Z+W.k)*W.β-W.O/W.l*W.A*(W.Z+W.H)+
    (W.v₁+W.O/W.l*W.A^2)*W.j) = W.h
  rw [h,hc,show 2/(1+W.C) = 2*(1/(1+W.C)) by ring]
  linarith only [congrArg (fun t => 2*(1/(1+W.C))*W.A*t) h₁]

theorem K_eq (hl : 0 < W.l) : W.params.K = W.K := by
  have h₁ : (W.O/W.l)*(W.Z+W.H-W.A*W.j) = W.O*W.φ := by rw [cancel]; field_simp
  rw [Quartic.Params.K]
  change W.k^2+W.params.R₁*W.j^2-W.Z*(2*W.α+W.Z+W.g*W.u*W.R)-W.O/W.l*(W.Z+W.H)^2 = W.K
  have h₂ : W.params.R₁ = W.v₁+W.O/W.l*W.A^2 := by
    change 2*W.δ*(W.α+W.Z+W.g*(1+W.C)+W.k)+W.O/W.l*W.A^2+W.κ*(1+W.C) = _
    unfold v₁ R; ring
  rw [K,h₂,show W.g*W.u = 2*W.H by unfold H; ring]
  linarith only [congrArg (fun t => (W.A*W.j+W.Z+W.H)*t) h₁]

theorem m_eq (hl : 0 < W.l) (hc : W.c = 1/(1+W.C)) : W.params.m = W.h₀ := by
  rw [Quartic.Params.m,h_eq _ hl hc]
  change W.α*W.β+W.C*W.h/2-(-2*W.κ*W.t)/2 = _
  unfold h₀; ring

theorem J_eq (hl : 0 < W.l) :
    Quartic.lossValue W.params.a₁ W.params.l₁ W.params.β W.params.δ W.params.j = W.J := by
  have h₁ : (W.O/W.l)*(W.Z+W.H-W.A*W.j) = W.O*W.φ := by rw [cancel]; field_simp
  change W.α+W.Z+W.H*(W.C+1)+W.O/W.l*(W.Z+W.H)+W.k-
    (W.lam*(W.C+1)/2+W.O/W.l*W.A)*W.j = _
  unfold J R
  linarith only [h₁]

theorem reduced_eq (hl : 0 < W.l) (y a v : ℝ) :
    W.l*((y+W.O/W.l*W.A)^2-(a+W.O/W.l)*(v+W.O/W.l*W.A^2)) = W.reduced y a v := by
  unfold reduced
  field_simp
  ring

end Data

theorem good {s : ℕ} (hs : 3 ≤ s) : (input s).Good := by
  obtain ⟨h₁,h₂,h₃⟩ := valid_numbers hs
  refine ⟨(probs hs).1,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs),
    odds_pos hs,?_,h₁,h₂,h₃⟩
  change 1-x s = 1/(1+odds s)
  have hx : 0 < 1-x s := by linarith [(phase_bounds hs).2,(probs hs).1,(probs hs).2.2]
  rw [eq_div_iff (by have := odds_pos hs; positivity : (1:ℝ)+odds s ≠ 0),odds]
  field_simp
  ring

end
end FixT.Light
