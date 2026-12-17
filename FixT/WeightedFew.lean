module

public import FixT.WeightedUp

/-! The two finite parameter rows for four through seven colours. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube FixT.Trunc
namespace FixT
noncomputable section

variable {s : ℕ} {b : Chain s} {W : Weighted}

theorem small_mono (hs : 3 ≤ s) (hs' : s ≤ 6) (e : Bool) {x y : ℝ}
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    (smallW s e).posCost x ≤ (smallW s e).posCost y := by
  let W := smallW s e
  have hl : 0 < W.posLin+2*min W.posQuad 0 := (small_checks hs hs' e).2.2.2.2.2.1
  have hh : 0 ≤ W.posLin+W.posQuad*(x+y) := by
    rcases le_total W.posQuad 0 with hn|hn
    · rw [min_eq_left hn] at hl
      linarith only [hl,mul_le_mul_of_nonpos_left (show x+y ≤ 2 by linarith) hn]
    rw [min_eq_right hn] at hl
    linarith only [hl,mul_nonneg hn (show 0 ≤ x+y by linarith)]
  change W.posCost x ≤ W.posCost y
  unfold Weighted.posCost
  linarith only [mul_nonneg (sub_nonneg.mpr h) hh]

theorem fit_cap (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s) (ha : b.a < 1/10)
    (hm : b.m < 1/4) (he : b.MergeSmall) : capInput s b.a b.y b.ν := by
  intro hn e
  have h := Fit.small hs hs' e
  let W := smallW s e
  have hu' := h.unit_eq
  have hmax : b.posMax ≤ capW s W := by
    have hh := b.pos_norm_small hs hs' hu ha hm he
    rwa [min_eq_right hn,← hu'] at hh
  have hcap : capW s W ≤ 1 := (small_checks hs hs' e).2.2.2.2.2.2.2.2.2
  dsimp only
  rw [hu',b.y_eq hs,b.ν_eq hs]
  apply h.expectation hs hu ha hm
  apply h.uniform_price hs hu ha (small_rate hs hs')
  intro w hw hw'
  rw [zero_mul,sub_zero]
  exact (sub_le_self _ (mul_nonneg h.lam.le (le_max_left ..))).trans
    (small_mono hs hs' e hw (hw'.trans hmax) hcap)

theorem fit_joint (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s) (ha : b.a < 1/10)
    (hm : b.m < 1/4) : jointInput s b.a b.y b.ν := by
  have h := Fit.small hs hs' true
  let W := smallW s true
  have ht : 0 < W.tangent := (small_checks hs hs' true).2.2.2.2.1
  have hz := (small_rate hs hs').pos
  unfold jointInput
  dsimp only
  rw [h.unit_eq,b.y_eq hs,b.ν_eq hs]
  apply h.expectation hs hu ha hm
  apply h.uniform_price hs hu ha (small_rate hs hs')
  intro w hw hw'
  rw [zero_mul,sub_zero]
  exact W.joint_price hw (hw'.trans ((b.max_limit hs ha).2.2.trans_eq h.unit_eq.symm))
    h.lam.le ht.le hz le_rfl

theorem fit_third (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s) (ha : b.a < 1/10)
    (hm : b.m < 1/4) (e : Bool) : thirdInput s b.a b.y b.ν b.thirdLimit e := by
  have h := Fit.small hs hs' e
  let W := smallW s e
  unfold thirdInput divisor
  dsimp only
  rw [h.unit_eq,b.y_eq hs,b.ν_eq hs]
  apply h.weighted hs hu ha hm
  apply h.uniform_price hs hu ha (small_rate hs hs')
  intro w hw hw'
  exact (sub_le_self _ (mul_nonneg h.lam.le (le_max_left ..))).trans
    (W.tangent_bound hw (hw'.trans ((b.max_limit hs ha).2.2.trans_eq h.unit_eq.symm)))

theorem Chain.few_weighted (b : Chain s) (hs : 3 ≤ s) (hs' : s ≤ 6) (hu : Upper s)
    (ha : b.a < 1/10) (hm : b.m < 1/4) (he : b.MergeSmall) :
    capInput s b.a b.y b.ν ∧ jointInput s b.a b.y b.ν ∧
    ∀ e : Bool, thirdInput s b.a b.y b.ν b.thirdLimit e :=
  ⟨fit_cap hs hs' hu ha hm he,fit_joint hs hs' hu ha hm,fit_third hs hs' hu ha hm⟩

end
end FixT
