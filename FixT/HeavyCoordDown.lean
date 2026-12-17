module

public import FixT.HeavyCoordJump
public import FixT.HeavyCoordFall

/-! Decreasing coordinates. Both denominators disappear before taking limits. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube
namespace FixT.Heavy
noncomputable section

namespace Data
variable {W : Data}

theorem split_neg (h : W.Regular) (H : W.Checked) {w e p r y : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (hr : 0 < r) (hp : W.Q*p = W.g)
    (hjump : 4*r*y ≤ W.d*(4*r*(W.d*W.C*(e*w)*w+p*W.g*W.C^2*(e*w)) +
      W.g*((w-W.C*(e*w))+(1-r)^2*W.C^2*(e*w)-W.Q*(w-r*W.C*(e*w))^2))) :
    W.params.perWeight W.r 0 (-w) (y / -w) (((w-W.C*(e*w))-e*w)/ -w) ≤
      W.kN+W.negCost r w e := by
  have hl := H.lam
  have hR := zero_lt_one.trans_le H.r
  have hi : W.params.perWeight W.r 0 (-w) (y / -w) (((w-W.C*(e*w))-e*w)/ -w) =
      W.down w + W.lam*W.r*y/w + W.sM*W.r*(1-W.R*e) := by
    simp only [Quartic.Params.perWeight,params,down,u,Q,b₂,R]
    field_simp
    ring
  rw [hi]
  have h₁ := (add_le_add (add_le_add (down_bound h hw.le hw') (le_refl (W.lam*W.r*y/w)))
    (le_refl (W.sM*W.r*(1-W.R*e))))
  apply h₁.trans
  have hd : W.d*p = W.u*W.g := by rw [show W.d = W.u*W.Q by unfold d u Q;ring,mul_assoc,hp]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*r*w)
  rw [mul_add,mul_add,mul_div_assoc',show 4*r*w*(W.lam*W.r*y)/w = 4*r*(W.lam*W.r*y) by field_simp]
  unfold negCost I CJ Bp Dp Bp
  have hh := mul_le_mul_of_nonneg_left hjump (mul_pos hl hR).le
  field_simp
  linear_combination hh + 4*r*W.lam*W.r*W.g*W.C^2*e*w*hd

end Data

variable {s i : ℕ} {T : Table} {V : Edge}

theorem mid_down (hs : 3 ≤ s) (ht : Standard (s+1) V T) (hi : i ∈ V) (hd : T.Down V i) :
    T.midSlope s V i = T.beta (s+1) V i - T.eta (s+1) V i := by
  have hh := bern_congr (p := p (s+1)) (U := V.erase i) (f := diff i T.mid)
    (g := fun A => T.falls i A - T.dies i A) fun A ha => by
      obtain ⟨h₀,h₁⟩ := hd.split_M ht hi ha
      rw [diff,h₀,h₁];ring
  rw [Table.midSlope,Cube.slope,hh,bern_sub,mul_sub,
    show 1-p (s+1) = q (s+1) by linarith [(probs (by omega : 3 ≤ s+1)).2.2]]
  rfl

theorem neg_at (hs : 3 ≤ s) (hu : Upper s) (H : (input s).Checked)
    (ht : Standard (s+1) V T) (hi : i ∈ V) (hd : T.Down V i) (hw : 0 < T.downSize s V i)
    (hw' : T.downSize s V i ≤ 1) {r : ℝ} (hr : 0 < r) :
    let W := input s
    let w := T.downSize s V i
    W.params.item s V T W.r 0 i ≤ W.kN+W.negCost r w (T.eta (s+1) V i/w) := by
  intro W w
  let e := T.eta (s+1) V i/w
  have hη : T.eta (s+1) V i = e*w := (div_mul_cancel₀ _ hw.ne').symm
  have hβ : T.beta (s+1) V i = w-W.C*(e*w) := by
    rw [← hη];exact (add_sub_cancel_right ..).symm
  have h := jump_rate hs hu ht hi hd hr
  dsimp only at h
  rw [hη,hβ] at h
  rw [Quartic.Params.item,Table.gamma,Table.midRatio,hd.w_eq hs,mid_down hs ht hi hd,hη,hβ,mul_div_cancel_right₀ _ (show w ≠ 0 from hw.ne')]
  exact Data.split_neg (regular hs) H hw hw' hr (p_mul hs) h


variable {b : Chain s}

theorem marked_lt_one (hs : 3 ≤ s) (hu : Upper s) (hm : 1/4 ≤ b.m) : b.m < 1 := by
  obtain ⟨k⟩ := b.has_peak hs (by linarith)
  obtain ⟨h₀,h₁,_,_⟩ := k.bounds hs
  have hη : k.η ≤ 32/100 := by
    obtain ⟨h₁,h₂⟩ := k.cap_negative hs hu hm
    rcases hs.eq_or_lt with h|h
    · exact (h₁ h.symm).le
    linarith only [(h₂ h).1]
  have h₂ : k.η ≤ b.a := by linarith only [h₀,mul_nonneg (probs hs).1.le k.beta_nonneg]
  have hc : odds (s+1) ≤ 172/100 :=
    (LogComparison.simple_ranges (show 4 ≤ s+1 by omega)).2.2.1.le.trans
      (sub_le_self _ (mul_nonneg (by norm_num) (probs (by omega : 3 ≤ s+1)).1.le))
  have hx : x (s+1) ≤ 64/100 := by
    unfold odds at hc
    rw [div_le_iff₀ (Trunc.c_pos (by omega : 3 ≤ s+1))] at hc
    linarith
  have h₃ := mul_le_mul_of_nonneg_right ((odds_strict hs).le.trans hc) k.eta_nonneg
  have h₄ := mul_le_mul_of_nonneg_right hx b.ell_pos.le
  rw [k.identity hs]
  unfold Chain.ell at h₁ h₄
  linarith only [hη,h₁,h₂,h₃,h₄]

theorem negative_uniform (hs : 3 ≤ s) (hu : Upper s) (H : (input s).Checked) (hm : 1/4 ≤ b.m)
    (hη : ∀ {i} (k : Falling b i), k.η ≤ (input s).eta ∧
      (input s).aHat*k.η ≤ b.a*(input s).eta) (ε : ℝ) (hε : 0 < ε) :
    let W := input s
    ∀ᶠ n in along, ∀ i ∈ b.V n, (b.T n).w s (b.V n) i < 0 →
      W.params.item s (b.V n) (b.T n) W.r 0 i ≤ W.price b.a-W.offset b.a+ε := by
  intro W
  apply all_of_select
  intro i hi
  obtain ⟨k⟩ := falling_exists hs (b := b) (i := i) (hi.mono fun _ hn => ⟨hn.1,(not_imp.mp hn.2).1⟩)
  let w := fun n => (b.T n).downSize s (b.V n) (i n)
  let d := fun n => (b.T n).eta (s+1) (b.V n) (i n)/w n
  have hw : Converges w k.size := k.size_limit
  have hc : 1 ≤ W.C := (odds_gt_one hs).le
  obtain ⟨e,he,hl⟩ := bounded_limit (a := 0) (b := 1) (f := d) (by
    filter_upwards [k.down hs hu] with n hn
    obtain ⟨hb,hη⟩ := (b.T n).section_probs hs (b.V n) (i n)
    refine ⟨div_nonneg hη.1 hn.2.2.le,(div_le_one hn.2.2).mpr ?_⟩
    exact (le_mul_of_one_le_left hη.1 hc).trans (le_add_of_nonneg_left hb.1))
  have heq : e*k.size = k.η := tendsto_nhds_unique (hl.mul hw)
    (k.ηlim.congr' ((k.down hs hu).mono fun _ hn => (div_mul_cancel₀ _ hn.2.2.ne').symm))
  have hD : 0 < k.size → W.Q*(W.C*e) ≤ 1 := by
    intro hp
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul,mul_assoc,mul_assoc,heq,← mul_assoc]
    exact (k.constraints hs hu).2.2.2.2
  have ha := b.a_nonneg hs
  have hR : ∃ r : ℝ, 0 < r ∧ W.negCost r k.size e ≤ W.room b.a := by
    rcases le_total (W.C*e) (1/5) with h₁|h₁
    · exact ⟨4,by norm_num,Data.four_bound (regular hs) H (k.size_nonneg hs) he.1 h₁ ha⟩
    exact ⟨1,zero_lt_one,Data.one_bound (regular hs) H (k.size_nonneg hs) h₁ hD ha
      (heq.le.trans (hη k).1) (by rw [heq];exact (hη k).2)⟩
  obtain ⟨r,hr,hr'⟩ := hR
  have hn : Converges (fun n => W.kN+W.negCost r (w n) (d n))
      (W.kN+W.negCost r k.size e) := by
    have hh : Continuous (fun x : ℝ × ℝ => W.kN+W.negCost r x.1 x.2) := by
      unfold Data.negCost;fun_prop
    exact hh.continuousAt.tendsto.comp (hw.prodMk_nhds hl)
  have h₀ : k.size < 1 := (k.constraints hs hu).1.trans_lt (marked_lt_one hs hu hm)
  unfold Data.room at hr'
  have h₁ := hn.eventually_lt_const (by linarith only [hr',hε] :
    W.kN+W.negCost r k.size e < W.price b.a-W.offset b.a+ε)
  obtain ⟨n,hn₀,hn₁,hn₂,hn₃⟩ := (hi.and ((k.down hs hu).and
    ((hw.eventually_lt_const h₀).and h₁))).exists
  exact hn₀.2 fun _ => (neg_at hs hu H (b.standard n) hn₁.1 hn₁.2.1 hn₁.2.2 hn₂.le hr).trans hn₃.le

end
end FixT.Heavy
