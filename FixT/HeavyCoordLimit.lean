module

public import FixT.HeavyCoordRise

/-! Merge control supplies the lower bound on the marked middle event
whenever the selected coefficient has a positive limit. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube
namespace FixT.Heavy
noncomputable section
variable {s : ℕ} {b : Chain s} {i : ℕ → ℕ} {w l : ℝ}

theorem error_limit (hm : b.Merged)
    (hi : ∀ᶠ n in along, i n ∈ b.V n)
    (hw : Converges (fun n => b.rawSlope n (i n)) w) (hw' : 0 < w) :
    Converges (fun n => ∑ j ∈ (b.V n).erase (i n), Trunc.error s (b.V n) (b.T n) (i n) j ^2) 0 := by
  have he : Converges (fun n => b.pairRow n (i n)) 0 := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (sum_nonneg fun _ _ => sq_nonneg _)
    intro a ha
    filter_upwards [hi,hw.eventually_const_lt (half_lt_self hw'),
      hm (w/2) (a/2) (by positivity) (by positivity)] with n hn hn' hh
    exact (hh _ hn hn'.le).trans_lt (half_lt_self ha)
  let c := (1-p (s+1))/p (s+1)
  have hl := he.const_mul (c^2)
  rw [mul_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  rw [Chain.pairRow,mul_sum,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold Trunc.error Chain.rawSlope c
  split <;> simp [max_comm,mul_pow]

theorem mid_lower (hs : 3 ≤ s) (hm : b.Merged) (hm' : 1/4 ≤ b.m)
    (hi : ∀ᶠ n in along, i n ∈ b.V n)
    (hw : Converges (fun n => b.rawSlope n (i n)) w) (hw' : 0 < w)
    (hl : Converges (fun n => (b.T n).midOne s (b.V n) (i n)) l) :
    (input s).aL ≤ l := by
  obtain ⟨j,hj⟩ := b.mark hs (by linarith)
  let E := fun n => ∑ k ∈ (b.V n).erase (i n), Trunc.error s (b.V n) (b.T n) (i n) k ^2
  have he : Converges (fun n => Real.sqrt (E n)) 0 := by
    simpa only [Real.sqrt_zero] using (error_limit hm hi hw hw').sqrt
  have hp := (probs hs).1.le
  change p s/4 ≤ l
  have hh := (((b.peak_limit hs).1.sub he).const_mul (p s))
  rw [sub_zero] at hh
  apply le_trans (by linarith only [mul_le_mul_of_nonneg_left hm' hp] : p s/4 ≤ p s*b.m)
  apply le_of_tendsto_of_tendsto hh hl
  filter_upwards [hi,hj,hw.eventually_const_lt hw'] with n hn hj hn'
  have hj' : b.rawSlope n (j n) = -b.peakAt n := by rw [hj.2.2];exact hj.2.1.w_eq hs
  have hn₀ := (b.T n).downSize_bounds hs (b.V n) (j n)
  have hn₁ : 0 ≤ b.peakAt n := hj.2.2 ▸ hn₀.1
  have hne : i n ≠ j n := by intro h;rw [h,hj'] at hn';linarith
  have hh : Trunc.error s (b.V n) (b.T n) (i n) (j n) ≤ Real.sqrt (E n) :=
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun k => Trunc.error s (b.V n)
      (b.T n) (i n) k ^2) (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hne.symm,hj.1⟩))
  have hf : Trunc.fall s (b.V n) (b.T n) (j n) = b.peakAt n := by
    change max (-b.rawSlope n (j n)) 0 = _
    rw [hj',neg_neg,max_eq_left hn₁]
  apply le_trans _ (Trunc.section_middle hs hn hj.1 hne hj.2.1
    (b.standard n).extend (odds_strict hs).le (Chain.odds_times hs))
  rw [hf]
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hh) hp

namespace Data
variable {W : Data} {v w u a b : ℝ}

theorem above_limit {X Y A B : ℕ → ℝ} (hx : Converges X w) (hy : Converges Y u)
    (ha : Converges A a) (hb : Converges B b)
    (h : ∀ᶠ n in along, W.Above v (X n) (Y n) (A n) (B n)) :
    W.Above v w u a b := by
  have hl := (hx.const_mul W.L).const_add W.kP
  have ht := hx.mul ((hx.const_mul W.L).const_sub (v-W.kP))
  have hc : Continuous W.cap := by unfold cap;split <;> fun_prop
  have hcost : Continuous (fun x : ℝ × ℝ × ℝ => W.cost x.1 x.2.1 x.2.2) := by
    unfold cost;fun_prop
  have h₁ := hc.continuousAt.tendsto.comp (ha.sub hb)
  have h₂ := hcost.continuousAt.tendsto.comp ((hy.sub hx).prodMk_nhds (ha.prodMk_nhds hb))
  refine ⟨ge_of_tendsto (hl.add_const W.sM) (h.mono fun _ hn => hn.basic),
    le_of_tendsto_of_tendsto ht (h₁.const_mul W.sM) (h.mono fun _ hn => hn.first),?_⟩
  exact le_of_tendsto (((ht.sub ((ha.sub hb).const_mul W.sM)).const_mul W.Q).add
    (h₂.const_mul W.lam)) (h.mono fun _ hn => hn.second)

theorem Above.bound (h : W.Regular) (H : W.Checked) (hl : W.aL ≤ a) (hr : a ≤ W.aH)
    (ha : 0 ≤ w) (hb : 0 < w → W.aL ≤ b) (hb' : b ≤ W.U a-w)
    (ht : W.Above v w (W.U a) a b) : v ≤ W.price a := by
  rcases ha.eq_or_lt with hw|hw
  · have hh := ht.basic
    rw [← hw,mul_zero] at hh
    linarith only [hh,H.posA a hl hr,mul_nonneg H.L.le (Z_nonneg h H hl)]
  rcases le_total w W.cut with hm|hm
  · exact small_weight h H hl hr hm ht.basic (ht.first.trans
      (mul_le_mul_of_nonneg_left (cap_le (hb hw)) H.sM.le))
  exact large_weight h H hl hr hm (hb hw) hb' ht.second

end Data


theorem positive_uniform (hs : 3 ≤ s) (hu : Upper s) (H : (input s).Checked) (he : b.Merged)
    (hm : 1/4 ≤ b.m) (ha : (input s).aL ≤ b.a) (ha' : b.a ≤ (input s).aH)
    (ε : ℝ) (hε : 0 < ε) :
    let W := input s
    ∀ᶠ n in along, ∀ i ∈ b.V n, 0 < (b.T n).w s (b.V n) i →
      W.params.item s (b.V n) (b.T n) 1 0 i ≤ W.price b.a+ε := by
  intro W
  apply all_of_select
  intro i hi
  let X := fun n => b.rawSlope n (i n)
  let Y := fun n => 1-(b.T n).meanJ s (b.V n)
  let B := fun n => (b.T n).midOne s (b.V n) (i n)
  let v := W.price b.a+ε
  have hp : 0 < p s*rho s*b.ell := mul_pos (mul_pos (probs hs).1 (rho_pos hs)) b.ell_pos
  have hh : ∀ᶠ n in along, X n ∈ Set.Icc (0:ℝ) 1 ∧ B n ∈ Set.Icc (0:ℝ) 1 ∧
      B n ≤ Y n-X n ∧ W.Above v (X n) (Y n) (prob (s+1) (b.V n) (b.T n).middleRow) (B n) := by
    filter_upwards [hi,(b.mean_limit hs).eventually_const_lt hp] with n hn hj
    obtain ⟨hw',hv⟩ := not_imp.mp hn.2
    have hw : 0 < X n := hw'
    have hb : 0 ≤ B n ∧ B n ≤ Y n-X n := Table.midOne_bounds hs (b.standard n) hn.1
    have hy : Y n ≤ 1 := sub_le_self _ hj.le
    exact ⟨⟨hw.le,by linarith [hb.1,hb.2]⟩,⟨hb.1,by linarith [hb.2]⟩,hb.2,
      pos_at hs hu H (b.standard n) hn.1 hw' hj.le (le_of_not_ge hv)⟩
  obtain ⟨w,hw,hx⟩ := bounded_limit (f := X) (hh.mono fun _ hn => hn.1)
  obtain ⟨l,_,hl⟩ := bounded_limit (f := B) (hh.mono fun _ hn => hn.2.1)
  have hy : Converges Y (W.U b.a) := (b.mean_limit hs).const_sub 1
  have hl' := le_of_tendsto_of_tendsto hl (hy.sub hx) (hh.mono fun _ hn => hn.2.2.1)
  have ht := Data.above_limit hx hy b.middle_limit hl (hh.mono fun _ hn => hn.2.2.2)
  have hb := ht.bound (regular hs) H ha ha' hw.1
    (fun h => mid_lower hs he hm (hi.mono fun _ hn => hn.1) hx h hl) hl'
  exact (lt_add_of_pos_right _ hε).not_ge hb

end
end FixT.Heavy
