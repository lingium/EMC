module

public import FixT.WeightedFew

/-! The remaining weighted row at eight or more colours. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube FixT.Trunc
namespace FixT
noncomputable section
variable {s : ℕ} {b : Chain s}

theorem radius_inequality (hs : 7 ≤ s) :
    Trunc.unit s ≤ Trunc.posMax (p s)*(1+105/100*negMin (p s)) := by
  rcases le_or_gt 10 s with h|h
  · have hg : p s ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    have hp := (g_range hs).1
    apply (unit_le (by omega)).trans
    unfold Trunc.posMax negMin
    nlinarith
  interval_cases s <;> norm_num [Trunc.unit,Trunc.posMax,negMin,rho,odds,x,p,q,baseMass]

theorem big_coordinate (hs : 7 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4)
    (he : b.MergeSmall) (hn : negMin (p s) ≤ Trunc.unit s ^ 2 * b.ν) :
    b.posMax ≤ Trunc.posMax (p s) := by
  have hs' : 3 ≤ s := by omega
  have hp := unit_pos hs'
  have hν := (b.initial hs' hu ha).neg
  have h₁ := pow_le_one₀ hp.le (unit_le hs') (n := 2)
  have h₂ : negMin (p s) ≤ min b.ν (negMax (p s)) :=
    le_min (hn.trans (mul_le_of_le_one_left hν h₁))
      ((many_min hs).2.2.trans (mul_le_of_le_one_left
        (by unfold negMax; linarith [(g_range hs).2]) h₁))
  have h₃ := b.pos_norm_large hs hu ha hm he
  rw [div_le_iff₀ hp,Many.radius,div_mul_eq_mul_div,one_mul] at h₃
  apply h₃.trans
  have hn' := (many_min hs).1.trans_le h₂
  rw [div_le_iff₀ (by positivity)]
  exact (radius_inequality hs).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    (by unfold Trunc.posMax;have := (g_range hs).1;positivity))

theorem big_negative (hs : 7 ≤ s) {a : ℝ} (ha : 0 ≤ a) :
    let W := manyW s
    W.negCost (chiMax s) a ≤ W.n₀+W.n₁*a := by
  let W := manyW s
  obtain ⟨_,_,_,_,_,_,_,_,hn,hc,_⟩ := many_geometry hs
  have hh := (g_range hs).2
  have hC : 0 < W.C := odds_pos (by omega : 3 ≤ s)
  have hV : W.negSlope = W.npoly := by
    have hq : fourthFactor W.g = 1-4*W.g+W.g^2 :=
      max_eq_left (by change 0 ≤ 1-4*p s+(p s)^2; nlinarith)
    rw [Weighted.negSlope,Weighted.N,hq]; rfl
  change W.negCost (chiMax s) a ≤ W.n₀+W.n₁*a
  rw [Weighted.negCost,many_chi hs,Weighted.n₀,Weighted.n₁,hV,← mul_div_assoc]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  have hne : 0 ≤ W.npoly*W.C*a := mul_nonneg (mul_pos hn hC).le ha
  change 0 < W.C*(1-W.g^2)-1 at hc
  linarith only [mul_nonneg (mul_nonneg hne (sq_nonneg W.g)) hc.le]

theorem big_price (hs : 7 ≤ s) {a w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ Trunc.posMax (p s)) :
    let W := manyW s
    W.posCost w-W.lam*max 0 (8/9*a-1/6*(W.U-w)) ≤ W.p₀+(-4/25)*a := by
  let W := manyW s
  have hg := g_range hs
  obtain ⟨_,_,_,_,_,_,hl,_,_,_,hlin,_⟩ := many_geometry hs
  have hm : 0 ≤ W.posQuad := by
    unfold Weighted.posQuad
    apply mul_nonneg (sq_nonneg _)
    change 0 ≤ 1-4*p s+(p s)^2
    linarith only [hg.2,sq_nonneg (p s)]
  have he : W.U ≤ 1 := (Fit.many hs).unit_eq.le.trans (unit_le (by omega))
  let M := max 0 (8/9*a-1/6*(W.U-w))
  have h₁ : 18/100*M ≤ W.lam*M :=
    mul_le_mul_of_nonneg_right (by change 18/100 ≤ (manyW s).lam;linarith only [hl]) (le_max_left ..)
  have h₂ : 8/9*a-1/6*(W.U-w) ≤ M := le_max_right ..
  have h₃ : 3/100 ≤ W.posLin := by change 3/100 ≤ (manyW s).posLin;linarith only [hlin]
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hw' 2) hm
  change W.posCost w-W.lam*M ≤ W.p₀+(-4/25)*a
  rw [Weighted.p₀,show W.g = p s from rfl]
  unfold Weighted.posCost
  linarith only [h₁,h₂,he,h₄,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hw')]

theorem Chain.many_weighted (b : Chain s) (hs : 7 ≤ s) (hu : Upper s)
    (ha : b.a < 1/10) (hm : b.m < 1/4) (he : b.MergeSmall) :
    Many.capInput s b.a b.y b.ν := by
  let W := manyW s
  intro hn
  have hs' : 3 ≤ s := by omega
  have h := Fit.many hs
  have hb := big_coordinate hs hu ha hm he hn
  have hprice : Fit.LimitPos W b (W.p₀+(-4/25)*b.a) 0 := by
    apply h.uniform_price hs' hu ha (many_rate hs)
    intro w hw hw'
    rw [zero_mul,sub_zero]
    exact big_price hs hw (hw'.trans hb)
  rw [b.y_eq hs',b.ν_eq hs']
  apply (h.expectation hs' hu ha hm hprice).trans
  unfold Weighted.expectation
  dsimp only
  have hn' := div_nonneg (b.negative_limit_bound hs').1 (sub_nonneg.mpr b.mass.le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (big_negative hs (b.a_nonneg hs')) hn')

end
end FixT
