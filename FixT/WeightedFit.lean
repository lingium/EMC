module

public import FixT.Trace

/-! The common limit inequality in C.2, with a free upper bound on
increasing-coordinate contributions and a free cubic correction. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube FixT.Quartic
namespace FixT
noncomputable section

variable {s : ℕ} {W : Trunc.Weighted} {b : Chain s}

structure Fit (s : ℕ) (W : Trunc.Weighted) : Prop where
  g : W.g = p s
  C : W.C = odds s
  b : W.b = baseMass s
  c : W.c = 1-x s
  rho : W.ρ = rho s
  geom : W.geometry
  lam : 0 < W.lam
  r : 0 < W.r
  N : 0 < W.N
  neg : 0 < W.negSlope

namespace Fit
variable (h : Fit s W)

include h

theorem unit_eq : W.U = Trunc.unit s := by simp only [Trunc.unit,Trunc.Weighted.U,Trunc.Weighted.eps,h.g,h.rho]

theorem inv (hs : 3 ≤ s) : W.c = (1+W.C)⁻¹ := by
  rw [h.c,h.C,← one_div,eq_div_iff (LogComparison.group_pos hs).1.ne',odds]
  have := Trunc.c_pos hs
  field_simp
  ring

theorem valid (hs : 3 ≤ s) : W.params.Valid :=
  W.valid (h.inv hs) (by rw [h.C]; exact (LogComparison.group_pos hs).1) h.geom

theorem value_eq (hs : 3 ≤ s) (b : Chain s) (pp pn : ℝ) :
    W.params.atLimit b W.r + pp*(b.v-b.negEnergy)+pn*b.negEnergy =
      W.value b.a b.v b.negEnergy pp pn W.M := by
  have hgp : 0 < W.g := h.g.symm ▸ (probs hs).1
  obtain ⟨hh,hk,_,hm⟩ := W.identify (h.inv hs)
  have hV : W.V = secondParam s := by
    rw [Trunc.Weighted.V,Trunc.Weighted.eps,h.g,h.rho,h.C,(C_param hs).1]
    ring
  have hx : 1-W.b = x (s+1) := by rw [h.b]; simp [x,baseMass]
  have he : W.eps = p s*FixT.rho s := by rw [Trunc.Weighted.eps,h.g,h.rho]
  rw [← W.functional_eq hgp,he,hV,hx,h.b]
  unfold Params.atLimit Params.core Trunc.Weighted.functional
  rw [hk,hm,hh]
  simp only [Trunc.Weighted.params,zero_mul,mul_zero,add_zero,one_mul,sub_zero,Chain.ell]
  ring

theorem negative (hs : 3 ≤ s) (hu : Upper s) (hm : b.m < 1/4)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in along, ∀ i ∈ b.V n, (b.T n).w s (b.V n) i < 0 →
      W.params.item s (b.V n) (b.T n) W.r 0 i ≤ W.negCost (chiMax s) b.a + ε := by
  apply all_of_select
  intro i hi
  obtain ⟨k⟩ := falling_exists hs (b := b) (i := i) (hi.mono fun _ hn => ⟨hn.1,(not_imp.mp hn.2).1⟩)
  obtain ⟨hsize,_,_,he,hq⟩ := k.constraints hs hu
  let J := fun η => -(1-p s^2)*(chiMax s+(1-p s^2)*odds s*η)
  let Q := fun m η => 2*W.γ*(1-W.g)*W.r^2*(1+W.g+W.r*W.β)*(-m) +
      W.γ^2*(1-4*W.g+W.g^2)*W.r^4*m^2 - W.lam*W.r*J η
  have h₁ : Q k.size k.η ≤ W.negCost (chiMax s) b.a := by
    apply W.negative_price (η := k.η) (by rw [h.C]; exact (odds_pos hs).le)
      (mul_pos h.lam h.r).le h.N.le h.neg.le (k.size_nonneg hs) (hsize.trans hm.le)
    · rw [h.C,h.g]; exact he
    · rw [h.C,h.g]; exact hq
    · rw [h.C,h.g]
  have hJ := (((k.ηlim.const_mul ((1-p s^2)*odds s)).const_add (chiMax s)).const_mul (-(1-p s^2)))
  have hlim : Converges (fun n => Q ((b.T n).downSize s (b.V n) (i n))
      ((b.T n).eta (s+1) (b.V n) (i n))) (Q k.size k.η) :=
    ((k.size_limit.neg.const_mul (2*W.γ*(1-W.g)*W.r^2*(1+W.g+W.r*W.β))).add
      ((k.size_limit.pow 2).const_mul (W.γ^2*(1-4*W.g+W.g^2)*W.r^4))).sub
      (hJ.const_mul (W.lam*W.r))
  have hg := k.gain_control hs hu 1 zero_le_one le_rfl
  obtain ⟨n,hn,hd,hg,hK⟩ := (hi.and ((k.down hs hu).and (hg.and
    (hlim.eventually_lt_const (show Q k.size k.η < W.negCost (chiMax s) b.a+ε by linarith))))).exists
  apply hn.2
  intro _
  refine le_trans ?_ hK.le
  dsimp only [Params.item,Params.perWeight,Trunc.Weighted.params,Q,J]
  rw [hd.2.1.w_eq hs]
  linarith only [mul_le_mul_of_nonneg_left hg (mul_pos h.lam h.r).le]

end Fit
end
end FixT
