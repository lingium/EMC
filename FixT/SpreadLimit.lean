module

public import FixT.SpreadBound

/-! Tail scalar limits. No identification of the variable finite grounds is needed. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Spread
namespace FixT.Chain.Heads
noncomputable section
variable {s : ℕ} {b : Chain s} (H : b.Heads)

def vAt (n : ℕ) := Spread.tau s (b.T n) (b.V n) (H.H n)
def mAt (n : ℕ) := Spread.M s (b.T n) (b.V n) (H.H n)
def aAt (n : ℕ) := Spread.alpha s (b.T n) (b.V n) (H.H n)
def bAt (n : ℕ) := Spread.beta s (b.T n) (b.V n) (H.H n)
def v := along.limUnder H.vAt
def m := along.limUnder H.mAt

theorem v_limit (hs : 3 ≤ s) : Converges H.vAt H.v ∧ 0 ≤ H.v ∧ H.v ≤ H.α+odds (s+1)*H.α := by
  have hu : Converges (fun n => H.aAt n+odds (s+1)*H.bAt n) (H.α+odds (s+1)*H.α) :=
    H.mass.add ((H.tail_limit hs).const_mul (odds (s+1)))
  have hb : ∀ᶠ n in along, 0 ≤ H.vAt n ∧ H.vAt n ≤ H.aAt n+odds (s+1)*H.bAt n := by
    filter_upwards [H.sub,H.size,H.inc] with n hn hh hi
    exact tau_bounds hs hn hh hi
  obtain ⟨v,hv,hl⟩ := bounded_limit (f := H.vAt) (a := 0) (b := H.α+odds (s+1)*H.α+1)
    ((hb.and (hu.eventually_lt_const (by linarith : H.α+odds (s+1)*H.α <
      H.α+odds (s+1)*H.α+1))).mono (fun _ h => ⟨h.1.1,h.1.2.trans h.2.le⟩))
  rw [Heads.v,hl.limUnder_eq]
  exact ⟨hl,hv.1,le_of_tendsto_of_tendsto hl hu (hb.mono fun _ h => h.2)⟩

theorem m_limit (hs : 10 ≤ s) : Converges H.mAt H.m := by
  have hv := (H.v_limit (by omega)).1.eventually_lt_const (by linarith : H.v < H.v+1)
  obtain ⟨m,_,he⟩ := bounded_limit (a := 0) (b := H.v+1) (f := H.mAt) (by
    filter_upwards [H.sub,hv] with n hn h
    have hc := slope_comparison hs (b.standard n) hn
    exact ⟨hc.1,hc.2.1.trans h.le⟩)
  rw [Heads.m,he.limUnder_eq]
  exact he

theorem score_limit (hs : 10 ≤ s) (hu : Upper s) :
    level s*H.α ≤ control s H.α H.α + H.v ∧
      level s*H.α ≤ control s H.α H.α + H.m + (Spread.factor s-1)/4*H.v := by
  have hs' : 3 ≤ s := by omega
  have ha : Converges H.aAt H.α := H.mass
  have hb : Converges H.bAt H.α := H.tail_limit hs'
  have hv := (H.v_limit hs').1
  have hm := H.m_limit hs
  have hC : Converges (fun n => control s (H.aAt n) (H.bAt n)) (control s H.α H.α) := by
    have hc : Continuous (fun x : ℝ × ℝ => control s x.1 x.2) := by unfold Spread.control; fun_prop
    exact hc.continuousAt.tendsto.comp (ha.prodMk_nhds hb)
  refine ⟨le_of_tendsto_of_tendsto (ha.const_mul (level s)) (hC.add hv) ?_,
    le_of_tendsto_of_tendsto (ha.const_mul (level s))
      ((hC.add hm).add (hv.const_mul ((Spread.factor s-1)/4))) ?_⟩
  · filter_upwards [H.sub,H.size,H.inc] with n hn hh hi
    exact (signal_score hs hu (b.standard n) hn hh hi).1
  filter_upwards [H.sub,H.size,H.inc] with n hn hh hi
  exact (signal_score hs hu (b.standard n) hn hh hi).2

theorem tail_abs (hs : 10 ≤ s) (hu : Upper s) (hm : b.m < 1/4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in along, ∀ i ∈ b.V n \ H.H n,
      |W s (b.T n) (b.V n) i| ≤ max H.θ (26/100)+ε := by
  have hs' : 3 ≤ s := by omega
  filter_upwards [H.tail _ hε,(b.peak_limit hs').1.eventually_lt_const hm] with n ht hn i hi
  have hiv := (mem_sdiff.mp hi).1
  have hr := slope_mono hs' (b.standard n) hiv
  have h₁ : -b.rawSlope n i ≤ b.peakAt n :=
    (le_max_left ..).trans ((b.peak_fall hs' hu n).2 i hiv)
  have hp : -26/100 ≤ b.fullSlope n i := by
    by_contra! hl
    change (0 ≤ b.rawSlope n i ∧ b.rawSlope n i ≤ b.fullSlope n i ∧ _) ∨
      (_ ∧ b.rawSlope n i ≤ Spread.ratio s*b.fullSlope n i ∧ _) at hr
    rcases hr with ⟨_,_,_⟩|⟨_,hh,_⟩
    · linarith
    linarith only [hh,h₁,hn,hl,mul_le_mul_of_nonpos_right (ratio_large hs).1
      (show b.fullSlope n i ≤ 0 by linarith)]
  change |b.fullSlope n i| ≤ _
  exact abs_le.mpr ⟨by linarith only [hp,le_max_right H.θ (26/100),hε],
    (ht i hi).trans (add_le_add (le_max_left ..) le_rfl)⟩

theorem fourth_limit (hs : 10 ≤ s) (hu : Upper s) (hm : b.m < 1/4) (u : ℝ) :
    4*u^3*H.m - 3*u^4*H.α + 9/16*(4*(-2*u/3)^3*(H.m-H.v)-3*(-2*u/3)^4*H.α) ≤
      H.v*(3*H.v+(1-39/10*p s)*max H.θ (26/100)^2) := by
  have hs' : 3 ≤ s := by omega
  have ha : Converges H.aAt H.α := H.mass
  have hb : Converges H.bAt H.α := H.tail_limit hs'
  have hv := (H.v_limit hs').1
  have hm' := H.m_limit hs
  have hl := ((hm'.const_mul (4*u^3)).sub (ha.const_mul (3*u^4))).add
    ((((hm'.sub hv).const_mul (4*(-2*u/3)^3)).sub
      (hb.const_mul (3*(-2*u/3)^4))).const_mul (9/16))
  have hh := (((((accuracy.const_add (max H.θ (26/100))).pow 2).const_mul
    (1-39/10*p s)).const_add (3*H.v)).const_mul H.v)
  rw [add_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards with j
  let ε := 1/((j:ℝ)+1)
  let x := max H.θ (26/100)+ε
  apply le_of_tendsto_of_tendsto hl (hv.mul ((hv.const_mul 3).add_const ((1-39/10*p s)*x^2)))
  filter_upwards [H.sub,H.size,H.inc,H.tail_abs hs hu hm (by unfold ε; positivity : 0 < ε)]
    with n hn hh hi ht
  exact (fourth_lower hs hn hh hi u).trans (fourth_upper hs hn hh ht)

theorem pivot_limit (hs : 10 ≤ s) (hu : Upper s) (hθ : 27/100 < H.θ) (ha' : H.α ≤ 1/10) :
    8/100 ≤ max (1/4) H.θ*H.α + 735/1000*H.v := by
  have hs' : 3 ≤ s := by omega
  have ht : 3 ≤ s+1 := by omega
  have hθ' : 0 < H.θ := by linarith
  let w := fun n => b.fullSlope n (H.i n)
  let e := fun n => pivotMean s (b.T n) (b.V n) (H.H n) (H.i n)
  have hw : Converges w H.θ := H.pivot hθ'
  have ha : Converges H.aAt H.α := H.mass
  have hb : Converges H.bAt H.α := H.tail_limit hs'
  have hv := (H.v_limit hs').1
  have hA : 0 ≤ H.α := (by have := (probs ht).1; positivity : 0 ≤ 4*p (s+1)/7).trans H.lower
  have hθm : H.θ ≤ 64/100 := H.limit.trans ((tail_cut hs').le.trans
    (mul_le_of_le_one_right (by norm_num) (Trunc.unit_le hs')))
  have he : ∀ᶠ n in along, w n + H.aAt n - H.bAt n ≤ e n ∧ e n ≤ 1 := by
    filter_upwards [H.sub,H.size,H.inc,H.place hθ'] with n hn hh hi h
    have h₁ := pivot_means hs hn hh hi h
    exact ⟨h₁.1,h₁.2.1⟩
  obtain ⟨x,_,hx⟩ := bounded_limit (f := e) (a := 0) (b := 1) (by
    filter_upwards [he,((hw.add ha).sub hb).eventually_const_lt
      (by linarith : 0 < H.θ + H.α - H.α)] with n hn ht
    exact ⟨ht.le.trans hn.1,hn.2⟩)
  have hlow : H.θ ≤ x := by
    have hh := le_of_tendsto_of_tendsto ((hw.add ha).sub hb) hx (he.mono fun _ h => h.1)
    rwa [add_sub_cancel_right] at hh
  have hv' : p s * H.θ^2 ≤ H.v := by
    apply le_of_tendsto_of_tendsto ((hw.pow 2).const_mul (p s)) hv
    filter_upwards [H.sub,H.size,H.place hθ'] with n hn hh hi
    rw [vAt,tail_identity hs' hn hh]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => W s (b.T n) (b.V n) j^2) (fun _ _ => sq_nonneg _) hi)
      (probs hs').1.le
  apply pivot_criterion hs hA ha' hθ.le hθm hv' hlow
  have hm := ((((hb.const_mul (Spread.factor s)).sub ha).div_const (p s)).add hw).add
    (hb.const_mul (Spread.factor s-1))
  have hl := (((((hm.const_sub (level s)).const_mul (6/5*q (s+1))).sub_const
    (9/25*(1-2*H.θ))).mul hx).sub_const (9/25*H.θ^2))
  have hr := ((hv.sub ((hw.pow 2).const_mul (p s))).const_mul (Spread.factor s^2)).add
    ((ha.add (hb.const_mul (Spread.factor s^2*odds (s+1)))).const_mul (p s^2*q (s+1)))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [H.sub,H.size,H.inc,H.place hθ'] with n hn hh hi h
  exact pivot_variance hs hu (b.standard n) hn hh hi h H.θ

theorem spread (hs : 10 ≤ s) (hu : Upper s) (hm : b.m < 1/4) :
    8/100 ≤ max (1/4) H.θ*H.α+735/1000*H.v := by
  have hp := (probs (by omega : 3 ≤ s+1)).1
  have hA : 0 < H.α := lt_of_lt_of_le (by positivity) H.lower
  obtain ⟨_,hl,hr⟩ := H.v_limit (by omega)
  obtain ⟨h₁,h₂⟩ := H.score_limit hs hu
  exact scalar_bound hs hA hl hr h₁ h₂ (H.fourth_limit hs hu hm) (H.pivot_limit hs hu)

end
end FixT.Chain.Heads
