module

public import FixT.SpreadGain

/-! Passing the cap, head and tail estimates to the common limit. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube FixT.Trunc
namespace FixT.Chain
noncomputable section
variable {s : ℕ} (b : Chain s)

theorem adapted_cap (hs : 3 ≤ s) (ha : b.a < 1/10) {d : ℝ} (hd : 0 ≤ d)
    (hw : b.posMax/Trunc.unit s ≤ 1/(1+d)) :
    ∃ D : ℕ → ℝ, Converges D d ∧ ∀ᶠ n in along,
      0 ≤ D n ∧ D n ≤ d ∧ ∀ i ∈ b.V n, b.normSlope n i ≤ 1/(1+D n) := by
  let R := fun n => max (1/(1+d)) (b.maxAt n/Trunc.unit s)
  have hp : 0 < 1/(1+d) := by positivity
  have hr : Converges R (1/(1+d)) := by
    have hh := tendsto_const_nhds (x := 1/(1+d)) |>.max ((b.max_limit hs ha).1.div_const (Trunc.unit s))
    rwa [max_eq_left hw] at hh
  refine ⟨fun n => (R n)⁻¹-1,?_,?_⟩
  · simpa using (hr.inv₀ hp.ne').sub_const 1
  filter_upwards [b.max_bounds hs ha] with n hn
  have hu := unit_pos hs
  have hl : 1/(1+d) ≤ R n := le_max_left ..
  have hh : R n ≤ 1 := max_le ((div_le_one (by positivity : 0 < 1+d)).mpr (by linarith))
    ((div_le_one hu).mpr hn.2)
  have hx := inv_anti₀ hp hl
  rw [one_div,inv_inv] at hx
  refine ⟨sub_nonneg.mpr ((one_le_inv₀ (hp.trans_le hl)).mpr hh),by linarith,?_⟩
  intro i hi
  change (Trunc.unit s)⁻¹*b.rawSlope n i ≤ 1/(1+((R n)⁻¹-1))
  rw [inv_mul_eq_div,add_sub_cancel,one_div,inv_inv]
  exact (div_le_div_of_nonneg_right (b.maxAt_le n hi) hu.le).trans (le_max_right ..)

namespace Heads
open FixT.Spread
variable {b} (H : b.Heads)

theorem head_choice (hs : 3 ≤ s) (hu : Upper s) :
    ∃ S : ℕ → ℝ, Converges S (max (1/4) H.θ) ∧ ∀ᶠ n in along,
      0 ≤ S n ∧ S n ≤ 64/100 ∧ ∀ j ∈ H.H n, 0 ≤ b.normSlope n j ∧
        Spread.ratio s*S n ≤ max (1/4) (b.normSlope n j) := by
  have hθm : H.θ ≤ 64/100 := H.limit.trans ((tail_cut hs).le.trans
    (mul_le_of_le_one_right (by norm_num) (Trunc.unit_le hs)))
  have h : ∃ R : ℕ → ℝ, Converges R H.θ ∧ ∀ᶠ n in along, ∀ j ∈ H.H n,
      Spread.ratio s*R n ≤ b.rawSlope n j := by
    rcases H.nonneg.eq_or_lt with hθ|hθ
    · refine ⟨fun _ => 0,by rw [← hθ];exact tendsto_const_nhds,?_⟩
      filter_upwards [H.sub,H.inc] with n hH hinc j hj
      rw [mul_zero]
      exact ((hinc j hj).signed hs hu (b.standard n) (hH hj)).1
    refine ⟨_,H.pivot hθ,?_⟩
    filter_upwards [H.sub,H.inc,H.head hθ] with n hH hinc ho j hj
    apply (mul_le_mul_of_nonneg_left (ho j hj) (ratio_pos hs).le).trans
    rcases slope_mono hs (b.standard n) (hH hj) with ⟨_,_,h⟩|⟨h,_,h'⟩
    · exact h
    exact (mul_nonpos_of_nonneg_of_nonpos (ratio_pos hs).le (h.trans h')).trans
      ((hinc j hj).signed hs hu (b.standard n) (hH hj)).1
  obtain ⟨R,hr,hR⟩ := h
  refine ⟨fun n => max (1/4) (min (R n) (64/100)),?_,?_⟩
  · have h' := tendsto_const_nhds (x := (1:ℝ)/4) |>.max (hr.min (tendsto_const_nhds (x := (64:ℝ)/100)))
    rwa [min_eq_left hθm] at h'
  filter_upwards [H.sub,H.inc,hR] with n hH hinc hR
  refine ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans (le_max_left ..),
    max_le (by norm_num) (min_le_right ..),?_⟩
  intro j hj
  have hj₀ : 0 ≤ b.rawSlope n j := ((hinc j hj).signed hs hu (b.standard n) (hH hj)).1
  have hr : b.rawSlope n j ≤ b.normSlope n j := le_mul_of_one_le_left hj₀
    ((one_le_inv₀ (unit_pos hs)).mpr (unit_le hs))
  refine ⟨hj₀.trans hr,?_⟩
  rw [mul_max_of_nonneg _ _ (ratio_pos hs).le]
  exact max_le_max (mul_le_of_le_one_left (by norm_num) (ratio_le hs))
    ((mul_le_mul_of_nonneg_left (min_le_left ..) (ratio_pos hs).le).trans ((hR j hj).trans hr))

include H in
theorem tail_gain (hs : 10 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4)
    {d : ℝ} (hd : 0 ≤ d) (hw : b.posMax/Trunc.unit s ≤ 1/(1+d)) :
    Many.ψ b.y+2*d*(b.y-b.raised Many.hi/Many.hi) ≤ b.raised Many.hi/Many.hi := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨D,hD,hd'⟩ := b.adapted_cap hs' ha hd hw
  obtain ⟨S,hS,hs₀⟩ := H.head_choice hs' hu
  have ht := b.threshold_limit hs' hu ha hm (by norm_num [Many.hi] : 0 < Many.hi)
  rw [show 1/(1+Many.hi) = 20/29 by norm_num [Many.hi]] at ht
  have hy := (((b.y_limit hs').const_mul 3).const_add 1).div_const 4
  have hl := (hS.mul (H.tail_limit hs')).add ((H.v_limit hs').1.const_mul (735/1000))
  have hr := hy.sub ((((hD.const_mul 2).const_add 1)).mul ht)
  have hh := le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [H.sub,H.size,b.mean_ready hs' ha,hs₀,H.tail_cutoff hs',hd']
      with n hn hc hmean hS' hT hD'
    exact Spread.tail_gain hs (b.standard n) hn hc hmean.2 hD'.1 hS'.1 hS'.2.1 hS'.2.2 hT hD'.2.2)
  unfold Many.ψ
  linarith only [hh,H.spread hs hu hm]

end Heads
end
end FixT.Chain
