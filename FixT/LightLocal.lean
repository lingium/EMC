module

public import FixT.WeightedTrunc

/-! From the individual light-case prices to a uniform limiting bound. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology
namespace FixT.Light
noncomputable section
variable {s : ℕ} {b : Chain s} {i : ℕ → ℕ}

theorem item_eq (s : ℕ) (T : Table) (V : Edge) (i : ℕ) :
    (input s).params.item s V T 1 (input s).t i = point T s V i := by
  unfold Quartic.Params.item Quartic.Params.perWeight point Data.basic
  simp only [Data.params,Data.u,Data.Q,Data.b₂]
  ring

theorem falling_ratio (hs : 3 ≤ s) (hu : Upper s) (k : Falling b i)
    {r : ℝ} (hr : Converges (fun n => (b.T n).proportion s (b.V n) (i n)) r) :
    0 < k.size → r₀ s ≤ r := by
  intro hm
  have hh : r*k.size = k.β := tendsto_nhds_unique (hr.mul k.size_limit)
    (k.βlim.congr' ((k.down hs hu).mono fun _ hn => (div_mul_cancel₀ _ hn.2.2.ne').symm))
  have hX : (input s).x = x (s+1) := by simp [input,Data.x,x,baseMass]
  have hB : (input s).b = 1-x (s+1) := by simp [input,baseMass,x]
  have he := (k.constraints hs hu).2.2.1
  have hc := odds_pos hs
  have hpos : 0 < 1-x (s+1) := by rw [← hB];exact (ratio_data hs).1
  rw [odds,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hpos] at he
  rw [r₀,div_le_iff₀ (ratio_data hs).2.2.1]
  apply (mul_le_mul_iff_left₀ hm).mp
  rw [mul_right_comm r,hh,Data.probe,Data.bx,hX,hB]
  change p s*x (s+1)*k.size ≤ k.β*((1-x (s+1))*odds s+p s*x (s+1))
  unfold Falling.size
  linarith only [mul_le_mul_of_nonneg_left he hc.le]

theorem negative_uniform (hs : 3 ≤ s) (hu : Upper s) (ha : 1/10 ≤ b.a)
    (hm : b.m ≤ 1/4) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in along, ∀ i ∈ b.V n, (b.T n).w s (b.V n) i < 0 →
      point (b.T n) s (b.V n) i ≤ (input s).price b.a + ε := by
  apply all_of_select
  intro i hi
  obtain ⟨k⟩ := falling_exists hs (b := b) (i := i) (hi.mono fun _ hn => ⟨hn.1,(not_imp.mp hn.2).1⟩)
  obtain ⟨r,hr,hlim⟩ := unit_limit (f := fun n => (b.T n).proportion s (b.V n) (i n))
    (fun n => (b.T n).fractions hs _ _)
  have hne := negative_bound hs (k.size_nonneg hs) ((k.constraints hs hu).1.trans hm)
    hr.1 hr.2 (falling_ratio hs hu k hlim) ha
  let W := input s
  have hg := ((hlim.const_sub 1).mul ((k.size_limit.const_mul W.d).add_const
    (p (s+1)*W.g*W.C))).add (((hlim.const_mul W.g).mul
      (((hlim.const_mul W.Q).mul k.size_limit).const_sub 1)).div_const 4)
  have hd := (k.size_limit.neg.const_mul (2*W.δ*W.u*(W.Q+W.β))).add
    ((k.size_limit.neg.pow 2).const_mul (W.δ^2*W.b₂))
  have htop := hd.add (hg.const_mul (W.lam*W.d))
  have hx := htop.eventually_lt_const (lt_add_of_le_of_pos hne hε)
  obtain ⟨n,hn,hn',hn''⟩ := (hi.and ((k.down hs hu).and hx)).exists
  have hb := hn'.2.1.gamma hs hu (b.standard n) hn'.1 (by norm_num : (0:ℝ) ≤ 4/5)
    (by norm_num) hn'.2.2
  apply hn.2
  intro _
  apply le_trans _ hn''.le
  rw [point,hn'.2.1.w_eq hs]
  change W.basic (-_) - W.lam*_ ≤ W.basic (-_) + W.lam*W.d*gain s _ _
  have hD : W.d = 1-p s^2 := rfl
  rw [hD]
  linarith only [mul_le_mul_of_nonneg_left hb (good hs).lam_pos.le]

theorem local_limit (hs : 3 ≤ s) (hu : Upper s) (ha : 1/10 ≤ b.a) (hm : b.m ≤ 1/4) :
    let W := input s
    W.params.LocalLimit b 1 W.t (W.price b.a) (W.price b.a) 0 0 := by
  let W := input s
  have hvel : W.ε = p s*rho s := by
    change p s*(p s*(rho s/p s)) = _
    rw [mul_div_cancel₀ _ (probs hs).1.ne']
  have hh := ((b.mean_limit hs).const_sub 1).const_mul W.L
  have hc := ((hh.const_add W.kP).sub
    ((b.middle_limit.min (tendsto_const_nhds (x := 1/10))).const_mul (W.ξ*W.cut)))
  have hp : 0 < p s*rho s*b.ell := mul_pos (mul_pos (probs hs).1 (rho_pos hs)) b.ell_pos
  have heq : W.price b.a = W.kP+W.L*(1-p s*rho s*b.ell)-W.ξ*W.cut*min b.a (1/10) := by
    rw [Data.price,hvel,min_eq_right ha,Chain.ell]; ring
  rw [← heq] at hc
  change W.params.LocalLimit b 1 W.t (W.price b.a) (W.price b.a) 0 0
  intro ε hε
  filter_upwards [negative_uniform hs hu ha hm ε hε,(b.mean_limit hs).eventually_const_lt hp,
    hc.eventually_lt_const (lt_add_of_pos_right (W.price b.a) hε)] with n hn hj hx i hi
  rw [item_eq,zero_mul,sub_zero]
  exact ⟨fun hw => (up_bound hs hu (b.standard n) hi (mixed_indices hs (b.standard n) hi hw)
    hw hj.le).trans hx.le,hn i hi⟩

end
end FixT.Light
