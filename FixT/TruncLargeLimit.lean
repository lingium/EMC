module

public import FixT.SpreadReach

/-! The varying direction of the two-square upper bound in the large range. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube FixT.Trunc
namespace FixT.Trunc
noncomputable section
variable {s : ℕ}

theorem Initial.many_strict {a y n L : ℝ} (h : Initial s a y n L) (hs : 7 ≤ s)
    (hn : n < negMax (p s)) : y < 1025/1000 := by
  obtain ⟨hg,hu⟩ := g_range hs
  have h₀ : 0 < coeff₀ s := by
    rw [coeff₀,many_chi hs]
    exact mul_pos (by nlinarith) (by positivity)
  have h₁ := (many_coefficients hs).2.2.1
  have ha := h.middle
  have hl : L < envelope s a (negMax (p s)) :=
    lt_of_le_of_lt h.mixed (mul_lt_mul_of_pos_left hn (by positivity))
  have hm := lt_of_le_of_lt h.first (add_lt_add_right
    (mul_lt_mul_of_pos_left hl (sq_pos_of_pos (unit_pos (by omega)))) _)
  have hh := ((accuracy.const_add y).const_mul (unit s^2)).const_mul
    (mu s-a*(1-p s^2)*rho s)
  rw [add_zero] at hh
  obtain ⟨i,hi⟩ := (hh.eventually_lt_const hm).exists
  by_contra! hbad
  have hp : 0 < 1/((i:ℝ)+1) := by positivity
  have h' : Initial s a (y+1/((i:ℝ)+1)) (negMax (p s)) (envelope s a (negMax (p s))) :=
    ⟨ha,h.small,h.neg.trans hn.le,by linarith [(many_min hs).2.1],le_rfl,hi.le⟩
  linarith only [h'.many_fine hs le_rfl,hbad,hp,ha]

namespace Many
theorem moving_continuous (s : ℕ) (a : ℝ) :
    Continuous (fun w : ℝ × ℝ × ℝ × ℝ × ℝ =>
      angleCost ((data s).rotation (rad (p s) w.2.2.2.2) a) s (31/50)
        w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) := by
  simp only [angleCost,Angle.bound,Angle.expense,Angle.reserve,Angle.intercept,Angle.coefficient,
    Angle.bias,Angle.slope,Angle.loss,Angle.d,Angle.cut,Angle.h,Angle.α,shiftCost,shifted,
    Mix.rotation,Mix.m,rad,ite_eq_right (by norm_num : (31:ℝ)/50 ≠ 0)]
  fun_prop

end Many
end
end FixT.Trunc

namespace FixT.Chain
noncomputable section
open FixT.Trunc.Many
variable {s : ℕ} (b : Chain s)

def yAt (n : ℕ) := Trunc.variance (p s) (b.V n) (b.normSlope n)

theorem moving_limit (hs : 7 ≤ s) :
    Converges (fun n => b.upperAt ((data s).rotation (rad (p s) (b.yAt n)) b.a) (31/50) n)
      (limitUpper s ((data s).rotation (rad (p s) b.y) b.a) b.a b.L b.y (31/50)) := by
  have hs' : 3 ≤ s := by omega
  rw [← cost_eq hs' _ _ _ _ _ rfl]
  have hh := (moving_continuous s b.a).continuousAt.tendsto.comp
    (b.middle_limit.prodMk_nhds ((b.mean_limit hs').prodMk_nhds ((b.rem_limit hs').prodMk_nhds
      ((b.L_limit hs').prodMk_nhds (b.y_limit hs')))))
  unfold upperAt midAt yAt
  simpa only [Converges,Function.comp_def,ell] using hh

theorem many_angular (hs : 7 ≤ s) (hu : Upper s) {r : ℝ} (hr : 31/200+18/10*p s ≤ r) (n : ℕ) :
    b.momAt r n ≤ b.upperAt ((data s).rotation r b.a) (31/50) n := by
  have hs' : 3 ≤ s := by omega
  have hp := data_good hs
  have hh : 0 ≤ ((data s).rotation r b.a).h := by
    rw [Mix.eval_h hp]
    exact (blend_bound hs).1.le
  refine b.actual_angular hs' hu _ _ (Mix.Valid hp r (b.a_nonneg hs')) hh (by norm_num) ?_ ?_ n
  · have hU : (data s).U = Trunc.unit s := by
      rw [Mix.U,Mix.ε,show (data s).ρ = rho s from (rho_eq hs).symm];rfl
    rw [Mix.rotation]
    dsimp only
    rw [hp.weighted,hU,div_eq_mul_inv]
    rfl
  refine fun _ => ⟨Mix.cut_ok hp hr b.a,?_⟩
  obtain ⟨hg,hg'⟩ := g_range hs
  unfold ridge
  nlinarith [unit_le hs']

theorem many_base (hs : 7 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4) :
    baseInput s b.a b.y b.L := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨hp,hp',he,hg,hg'⟩ := conditional_bias hs'
  have hv := b.y_limit hs'
  have hl := ((hv.const_add (43/100)).pow 2).mul hv.neg.rexp
  have hr := b.upper_limit hs' ((data s).rotation (43/100) b.a) (31/50) rfl
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [b.norm_range hs' hu ha hm] with n hn
  apply le_trans _ (b.many_angular hs hu (by linarith [(g_range hs).2] :
    31/200+18/10*p s ≤ 43/100) n)
  exact floor_exp hp.le hp'.le he hg.le hg' (fun i hi => (hn i hi).1) (by norm_num)

theorem many_peak (hs : 7 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4)
    (hy : 62/100 < b.y) (hy' : b.y < 1025/1000) :
    peakInput s b.a b.y b.L (b.raised Many.hi) := by
  have hs' : 3 ≤ s := by omega
  have hv := b.y_limit hs'
  have hz := (b.bump_limit hs' hu ha hm (by norm_num [Many.hi] : 0 ≤ Many.hi)).1
  have hl : Converges (fun n => (P₀ (p s) (b.yAt n) + T₀ (p s) (b.yAt n) *
      min (min (b.bumpAt Many.hi n) top) mid)*Real.exp (-(gamma (p s)*b.yAt n)))
      ((P₀ (p s) b.y+T₀ (p s) b.y*min (min (b.raised Many.hi) top) mid)*Real.exp (-(gamma (p s)*b.y))) := by
    have hc : Continuous (fun x : ℝ × ℝ => (P₀ (p s) x.1 + T₀ (p s) x.1*min (min x.2 top) mid) *
        Real.exp (-(gamma (p s)*x.1))) := by unfold P₀ T₀ R₀ rad;fun_prop
    exact hc.continuousAt.tendsto.comp (hv.prodMk_nhds hz)
  apply le_of_tendsto_of_tendsto hl (b.moving_limit hs)
  filter_upwards [b.norm_range hs' hu ha hm,hv.eventually_const_lt hy,hv.eventually_lt_const hy']
    with n hn h₁ h₂
  have hp := finite_product hs h₁.le h₂.le rfl (fun i hi => (hn i hi).1)
    (fun i hi => (hn i hi).2 Many.hi (by norm_num [Many.hi]) (by norm_num [Many.hi]))
  exact hp.trans (b.many_angular hs hu (by linarith only [rad_lower (g_range hs).1 h₂.le]) n)

theorem large_exclude (hs : 7 ≤ s) (hu : Upper s) (H : b.Heads)
    (he : b.MergeSmall) (ha : b.a < 1/10) (hm : b.m < 1/4)
    (hc : Many.capInput s b.a b.y b.ν) : False := by
  have h := b.initial (by omega) hu ha
  have hn := neg_normalized hs (large_negative hs h.middle h.small (h.many_rough hs).le
    (mul_le_mul_of_nonneg_left h.order (sq_nonneg _)) hc)
  have hL := b.many_base hs hu ha hm
  refine many_false hs h hc (fun _ => hL) ?_
  intro hy
  rcases hy.eq_or_lt with hy|hy
  · have h₀ := low_compare hs h.middle h.small (h.neg.trans h.order) (by linarith) hn.le
    rw [add_comm b.y] at h₀
    exact False.elim (h₀.not_ge (hL.trans (limit_upper hs h _)))
  exact ⟨_,H.reach hs hu ha hm he hn.le,b.many_peak hs hu ha hm hy (h.many_strict hs hn)⟩

end
end FixT.Chain
