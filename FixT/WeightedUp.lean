module

public import FixT.WeightedLimit

/-! Bounds on the increasing part in the truncation rows. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
open FixT.Trunc

variable {s : ℕ} {b : Chain s} {W : Weighted} {ξ ζ pp L : ℝ}

structure RateInput (s : ℕ) (ξ ζ : ℝ) : Prop where
  lower : 0 ≤ ξ
  upper : ξ < 1
  pos : 0 < ζ
  test : let g := p s
         let Δ := g^2*(1+g)/(16*(1-ξ))
         RateCriteria (1+Cube.midpoint g) (Δ*(1+odds s)) Δ (p (s+1)) ξ ζ

theorem RateInput.control (hs : 3 ≤ s) (hu : Upper s) (hi : RateInput s ξ ζ)
    {V : Edge} {T : Table} (h : Standard (s+1) V T) {i : ℕ} (hiv : i ∈ V)
    (hw : 0 < T.w s V i) (hm : 0 ≤ T.meanJ s V) (hU : 1-T.meanJ s V ≤ Trunc.unit s)
    (ha : prob (s+1) V T.middleRow ≤ 1/10) :
    max 0 (ξ*prob (s+1) V T.middleRow-ζ*(Trunc.unit s-T.w s V i)) ≤ T.gamma s V 1 i := by
  have hup := mixed_indices hs h hiv hw
  have hg := (probs hs).1
  have hξ := sub_pos.mpr hi.upper
  let Δ := p s^2*(1+p s)/(16*(1-ξ))
  have he : p s^2*(1+p s) ≤ 16*(1-ξ)*Δ := by
    unfold Δ;rw [mul_div_cancel₀ _ (by positivity)]
  have hb : rateFactor s 1 = 1 := by simp [rateFactor]
  refine le_trans ?_ (hup.rate_floor hs hu h hiv zero_le_one le_rfl hi.lower hi.upper.le hi.pos
    (by unfold Δ;positivity) he ?_ hw hm le_rfl ha)
  · apply max_le_max le_rfl
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hU le_rfl) hi.pos.le)
  · rw [hb,one_pow,mul_one,mul_one]
    exact hi.test

theorem small_rate (hs : 3 ≤ s) (hs' : s ≤ 6) : RateInput s (smallξ s) (smallζ s) := by
  interval_cases s <;> constructor <;>
    norm_num [smallξ,smallζ,p,Cube.midpoint,odds,x,q] <;>
    constructor <;> norm_num

theorem many_rate (hs : 7 ≤ s) : RateInput s (8/9) (1/6) := by
  obtain ⟨hg,hg'⟩ := g_range hs
  have hp : p (s+1) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 8 ≤ s+1 by omega))
  have hC : odds s ≤ 2 := by linarith [(LogComparison.simple_ranges (by omega : 4 ≤ s)).2.2.1]
  have hc := odds_pos (show 3 ≤ s by omega)
  have hm : 1+Cube.midpoint (p s) ≤ 107/100 := by rw [Cube.midpoint]; nlinarith
  let Δ := p s^2*(1+p s)/(16*(1-8/9))
  have hδ : Δ ≤ 14/1000 := by
    unfold Δ
    have hh := mul_le_mul (pow_le_pow_left₀ hg.le hg' 2) (add_le_add le_rfl hg')
      (by positivity : 0 ≤ 1+p s) (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hδ' : 0 ≤ Δ := by unfold Δ; positivity
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  change RateCriteria _ (Δ*(1+odds s)) Δ _ _ _
  constructor
  · nlinarith
  · linarith
  · have hh := mul_le_mul
      (show 1/6-(107/100:ℝ)/10 ≤ 1/6-(1+Cube.midpoint (p s))/10 by linarith)
      (show 1/6-(1/8:ℝ)*(8/9) ≤ 1/6-p (s+1)*(8/9) by linarith)
      (by norm_num) (by linarith)
    linarith

theorem Fit.uniform_price (h : Fit s W) (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10)
    (hr : RateInput s ξ ζ)
    (he : ∀ w, 0 ≤ w → w ≤ b.posMax →
      W.posCost w-W.lam*max 0 (ξ*b.a-ζ*(W.U-w)) ≤ pp-L*(W.U-w)) :
    Fit.LimitPos W b pp L := by
  intro ε hε
  apply all_of_select
  intro i hbad
  have hv := hbad.mono fun n hn => hn.1
  have hw := hbad.mono fun n hn => (not_imp.mp hn.2).1
  have hh := hbad.mono fun n hn => lt_of_not_ge (not_imp.mp hn.2).2
  obtain ⟨w,hbox,hw'⟩ := bounded_limit (f := fun n => b.rawSlope n (i n)) (a := 0) (b := 1) (by
    filter_upwards [hv,hw,b.max_bounds hs ha] with n hi h₁ h₂
    exact ⟨h₁.le, (b.maxAt_le n hi).trans (h₂.2.trans (unit_le hs))⟩)
  have hm := le_of_tendsto_of_tendsto hw' (b.max_limit hs ha).1
    (hv.mono fun n h => b.maxAt_le n h)
  have hprice := he w hbox.1 hm
  have hcost : Converges (fun n => W.posCost (b.rawSlope n (i n))) (W.posCost w) :=
    (hw'.const_mul W.posLin).add ((hw'.pow 2).const_mul W.posQuad)
  have hg := (tendsto_const_nhds (x := (0:ℝ))).max ((b.middle_limit.const_mul ξ).sub
    ((hw'.const_sub W.U).const_mul ζ))
  have hin := le_of_tendsto_of_tendsto
    (((hw'.const_sub W.U).const_mul L).const_sub (pp+ε)) (hcost.sub (hg.const_mul W.lam)) (by
      filter_upwards [hv,hw,hh,b.mean_ready hs ha,b.middle_limit.eventually_lt_const ha]
        with n hi hp hn hj ha'
      have hh := hr.control hs hu (b.standard n) hi hp hj.1 hj.2 ha'.le
      rw [h.unit_eq] at hn ⊢
      exact hn.le.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hh h.lam.le)))
  linarith only [hin,hprice,hε]

end
end FixT
