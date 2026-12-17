module

public import FixT.StrongLossScalar

/-! The two-section estimate at the limiting marked coordinate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube
namespace FixT.Heavy
noncomputable section

variable {s : ℕ} {b : Chain s}

def sectionAt (k : b.Peak) (n : ℕ) :=
  sectionMean s (prob (s+1) (b.V n) (b.T n).middleRow)
    ((b.T n).beta (s+1) (b.V n) (k.idx n)) ((b.T n).eta (s+1) (b.V n) (k.idx n))

theorem mean_limit (k : b.Peak) : Converges (sectionAt k) (sectionMean s b.a k.β k.η) := by
  have hc : Continuous (fun x : ℝ × ℝ × ℝ => sectionMean s x.1 x.2.1 x.2.2) := by
    unfold sectionMean;split <;> fun_prop
  exact hc.continuousAt.tendsto.comp (b.middle_limit.prodMk_nhds (k.high.prodMk_nhds k.low))

theorem square_nonneg (hs : 3 ≤ s) (k : b.Peak) :
    0 ≤ square s (sectionMean s b.a k.β k.η) k.η := by
  have hc : Continuous (fun x : ℝ × ℝ => square s x.1 x.2) := by unfold square;fun_prop
  apply ge_of_tendsto (hc.continuousAt.tendsto.comp ((mean_limit k).prodMk_nhds k.low))
  filter_upwards [k.marked] with n hn
  have hh := reduced_square hs (b.standard n) hn.1
  dsimp only at hh
  rw [reduced_mean hs (b.standard n) hn.1 hn.2.1] at hh
  have hp := conditional_bias hs
  exact ((bern_const _ _ _).ge.trans (bern_le hp.1.le hp.2.1.le
    (fun _ _ => mul_self_nonneg _))).trans hh

theorem strong_loss (hs : 3 ≤ s) (hu : Upper s) (hm : 1/4 ≤ b.m) (k : b.Peak)
    (_ha : (input s).aL ≤ b.a) (ha' : b.a ≤ (input s).aH) :
    AtMost (fun n => bern (p (s+1)) (b.V n) ((input s).params.extra (b.T n) s (b.V n)))
      ((input s).G * ((input s).floorCost b.a / (input s).Q)) := by
  let W := input s
  let μ := sectionMean s b.a k.β k.η
  have hq := (probs (by omega : 3 ≤ s+1)).2.1
  have hQ : 0 < W.Q := (regular hs).Q
  have hi : W.Q*q (s+1) = 1 := bias_inverse hs
  have hj : W.Q*p (s+1) = W.g := p_mul hs
  have hx : W.x = x (s+1) := by simp [W,Data.x,input,x,baseMass]
  have hh : q (s+1)*(W.charge b.a*W.Q)+p (s+1)/4*(x (s+1)*b.ell) = W.floorCost b.a/W.Q := by
    rw [eq_div_iff hQ.ne',Data.floorCost,hx,Chain.ell]
    linear_combination (W.charge b.a*W.Q)*hi+(x (s+1)*(1-b.a)/4)*hj
  have hc : Continuous (fun x : ℝ × ℝ => positiveBound s x.1 x.2) := by
    unfold positiveBound center square;fun_prop
  have hp := hc.continuousAt.tendsto.comp ((mean_limit k).prodMk_nhds k.low)
  have hl := ((hp.const_mul (q (s+1))).add (b.levels.1.const_mul (p (s+1)/4))).const_mul W.G
  apply atMost_of_limit hl
  · apply mul_le_mul_of_nonneg_left _ (good hs).G_pos.le
    exact (add_le_add (mul_le_mul_of_nonneg_left
      (positive_limit hs hm k ha' (square_nonneg hs k)) hq.le) le_rfl).trans_eq hh
  filter_upwards [k.marked] with n hn
  exact finite_loss hs hu (b.standard n) hn.1 hn.2.1

end
end FixT.Heavy
