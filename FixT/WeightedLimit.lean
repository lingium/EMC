module

public import FixT.WeightedFit
public import FixT.TruncMany

/-! A limiting upper price on the increasing coordinates and an optional
tangent loss imply the three scalar estimates required by C.2. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology FixT.Trunc
namespace FixT
noncomputable section

variable {s : ℕ} {W : Trunc.Weighted} {b : Chain s} {pp L : ℝ}

theorem Chain.third_scale (b : Chain s) (hs : 3 ≤ s) (n : ℕ) :
    third (p s) (b.V n) (b.rawSlope n) = Trunc.unit s^3*b.thirdAt n := by
  have hp := unit_pos hs
  rw [Chain.thirdAt,third,third,mul_left_comm,mul_sum (a := Trunc.unit s^3)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_pow,mul_max_of_nonneg _ _ hp.le,mul_zero]
  simp only [Chain.normSlope,weights,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,Chain.rawSlope]

namespace Fit

theorem positive_item (W : Weighted) (s : ℕ) (V : Edge) (T : Table) (i : ℕ) :
    W.params.item s V T 1 0 i =
      W.posCost (T.w s V i) - W.lam*T.gamma s V 1 i := by
  simp only [Quartic.Params.item,Quartic.Params.perWeight,Weighted.params,Weighted.posCost,
    Weighted.posLin,Weighted.posQuad]
  ring

def LimitPos (W : Weighted) (b : Chain s) (pp L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in along, ∀ i ∈ b.V n, 0 < b.rawSlope n i →
    W.posCost (b.rawSlope n i) - W.lam*(b.T n).gamma s (b.V n) 1 i ≤
      pp+ε-L*(W.U-b.rawSlope n i)

theorem weighted (h : Fit s W) (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4)
    (hl : LimitPos W b pp L) :
    L*Trunc.unit s^3*(b.y-b.ν-b.thirdLimit) ≤ W.value b.a b.v b.negEnergy pp
      (W.negCost (chiMax s) b.a) W.M := by
  have hc : W.params.LocalLimit b W.r 0 pp (W.negCost (chiMax s) b.a) W.U L := by
    intro ε hε
    filter_upwards [hl ε hε,h.negative hs hu hm ε hε] with n hp hn i hi
    rw [positive_item]
    exact ⟨hp i hi,hn i hi⟩
  have ht : Converges (fun n => L*(W.U*((b.T n).linearEnergy s (b.V n) - b.negAt n) -
      third (p s) (b.V n) (b.rawSlope n))) (L*Trunc.unit s^3*(b.y-b.ν-b.thirdLimit)) := by
    have hh := ((((b.v_limit hs).sub (b.neg_limit hs)).const_mul W.U).sub
      ((b.third_limit hs hu ha hm).const_mul (Trunc.unit s^3))).const_mul L
    simp_rw [b.third_scale hs]
    rw [show L*Trunc.unit s^3*(b.y-b.ν-b.thirdLimit) =
        L*(W.U*(b.v-b.negEnergy)-Trunc.unit s^3*b.thirdLimit) by
      rw [h.unit_eq,← b.y_eq hs,← b.ν_eq hs];ring]
    exact hh
  have he := W.params.total_limit hs hu (h.valid hs) h.g h.C hc ht
    (atMost_zero fun n => by simp [Quartic.Params.shift,Quartic.Params.adjustment,Weighted.params])
    (atMost_zero fun n => W.extra_zero hs hu (b.standard n))
  rwa [add_zero,add_zero,h.value_eq hs] at he

theorem expectation (h : Fit s W) (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4)
    (hl : LimitPos W b pp 0) :
    0 ≤ W.expectation b.a (b.v/(1-b.a)) (b.negEnergy/(1-b.a)) pp (W.negCost (chiMax s) b.a) := by
  have hp := sub_pos.mpr b.mass
  have he := h.weighted hs hu ha hm hl
  rw [zero_mul,zero_mul] at he
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_zero]
  apply he.trans_eq
  unfold Weighted.expectation Weighted.value
  dsimp only
  field_simp
  ring

theorem small (hs : 3 ≤ s) (hs' : s ≤ 6) (e : Bool) : Fit s (smallW s e) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := (small_checks hs hs' e).2
  exact ⟨rfl,rfl,rfl,rfl,rfl,h₁,h₆,h₇,h₂,h₃⟩

theorem many (hs : 7 ≤ s) : Fit s (manyW s) := by
  have h := many_geometry hs
  have hg := (g_range hs).2
  have hq : fourthFactor (manyW s).g = 1-4*(manyW s).g+(manyW s).g^2 :=
    max_eq_left (by change 0 ≤ 1-4*p s+(p s)^2; nlinarith)
  obtain ⟨_,_,_,_,_,_,hl,hN,hn,_⟩ := h
  have he : (manyW s).N = (manyW s).Npoly := by rw [Weighted.N,hq]; rfl
  have he' : (manyW s).negSlope = (manyW s).npoly := by rw [Weighted.negSlope,he]; rfl
  exact ⟨rfl,rfl,rfl,rfl,rfl,
    (many_tests (many_geometry hs) (by change (0:ℝ)<17/100; norm_num)).1,
    by linarith, by change (0:ℝ)<17/10;norm_num, hN.trans_eq he.symm,hn.trans_eq he'.symm⟩

end Fit
end
end FixT
