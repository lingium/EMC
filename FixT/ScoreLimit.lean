module

public import FixT.ScoreBounds

/-! Passing to the common limit in the upper and lower score bounds. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology

namespace FixT
noncomputable section
variable {s : ℕ}

def scoreCeiling (s : ℕ) (v l : ℝ) :=
  (1-p s^2)*v + p s^2*secondParam s*l - odds s*rho s*l - p s*(rho s*l)^2

theorem C_param (hs : 3 ≤ s) :
    secondParam s = odds s - (odds s-1)*(p s*rho s) ∧
    (1+odds s)*x (s+1) = odds s + p s*rho s := by
  have h := (probs hs).1
  unfold secondParam rho
  rw [mul_div_cancel₀ _ h.ne',show x (s+1) = 1-baseMass s by simp [baseMass,x]]
  constructor <;> ring

theorem rho_pos (hs : 3 ≤ s) : 0 < rho s := by
  rcases hs.eq_or_lt with h | h
  · subst s; norm_num [rho,baseMass,x,p,q,odds]
  have hh : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  have hp := (probs hs).1
  exact lt_of_lt_of_le (by nlinarith [pow_nonneg hp.le 3]) (LogComparison.rho_bounds h).1

theorem second_le (hs : 3 ≤ s) : secondParam s ≤ odds s := by
  rw [(C_param hs).1]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (odds_gt_one hs).le)
    (mul_nonneg (probs hs).1.le (rho_pos hs).le))

theorem odds_strict (hs : 3 ≤ s) : odds s < odds (s+1) := by
  have hb := (LogComparison.group_pos hs).2
  have he := (C_param hs).2
  have hx : 0 < 1-x (s+1) := by simpa [x,baseMass] using hb
  conv_rhs => unfold odds
  rw [lt_div_iff₀ hx]
  linarith only [he,mul_pos (probs hs).1 (rho_pos hs)]

theorem rho_linear (hs : 4 ≤ s) : 46/100 * p s ≤ rho s := by
  have hu : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hp := (probs (by omega : 3 ≤ s)).1
  apply le_trans _ (LogComparison.rho_bounds hs).1
  have hh : 0 ≤ 1/2-p s/6+11/100*p s^2-46/100 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 1/6-11/100*(p s+1/4))]
  linarith only [mul_nonneg hp.le hh]

namespace Chain
variable (b : Chain s)

theorem score_limit_bound (hs : 3 ≤ s) :
    ∃ f : ℕ → ℝ, Converges f (scoreCeiling s b.v b.ell) ∧
      ∀ n, (b.T n).weightedScore s (b.V n) ≤ f n := by
  have hm := b.mean_limit hs
  have h := (((b.v_limit hs).const_mul (1-p s^2)).add (b.second_limit.const_mul (p s^2))).sub
    (((hm.const_mul (odds s)).add (hm.pow 2)).div_const (p s))
  have he : (1-p s^2)*b.v + p s^2*(secondParam s*b.ell) -
      (odds s*(p s*rho s*b.ell)+(p s*rho s*b.ell)^2)/p s = scoreCeiling s b.v b.ell := by
    have hg := (probs hs).1
    unfold scoreCeiling
    field_simp; ring
  rw [he] at h
  exact ⟨_,h,fun n => (b.T n).weighted_upper hs _⟩

theorem score_floor (hs : 3 ≤ s) (hu : Upper s) :
    (1+odds s)*(x (s+1)*b.ell*(b.a-p s^2)-p s*(1+p s)*(baseMass s*b.ell)/4) ≤
      scoreCeiling s b.v b.ell := by
  obtain ⟨f,hf,hup⟩ := b.score_limit_bound hs
  obtain ⟨hk,hd⟩ := b.levels
  have he : 1-x (s+1)*b.ell-baseMass s*b.ell = b.a := by
    rw [show x (s+1) = 1-baseMass s by simp [baseMass,x],ell]; ring
  have hl := ((hk.mul (((hk.const_sub 1).sub hd).sub_const (p s^2))).sub
    ((hd.const_mul (p s*(1+p s))).div_const 4)).const_mul (1+odds s)
  rw [he] at hl
  apply le_of_tendsto_of_tendsto hl hf
  refine Eventually.of_forall fun n => le_trans ?_ (hup n)
  exact (mul_le_mul_of_nonneg_left (Table.joint_middle hs (b.standard n))
    (by have := odds_pos hs; positivity : 0 ≤ 1+odds s)).trans
    (Table.weighted_lower hs hu (b.standard n))

theorem score_nonneg (hs : 3 ≤ s) (hu : Upper s) : 0 ≤ scoreCeiling s b.v b.ell := by
  obtain ⟨f,hf,hup⟩ := b.score_limit_bound hs
  apply ge_of_tendsto hf
  refine Eventually.of_forall fun n => le_trans ?_ (hup n)
  let T := b.T n
  let V := b.V n
  obtain ⟨hz,hz',_,hg,hg'⟩ := conditional_bias hs
  refine le_trans ?_ (Table.weighted_lower hs hu (b.standard n))
  apply mul_nonneg (by have := odds_pos hs; positivity)
  rw [pair,← bern_const (p (s+1)) V 0]
  apply bern_le hz.le hz'.le
  intro A _
  apply mul_nonneg (flag_nonneg _)
  rw [disjointAvg,← bern_const (p s) (V \ A) 0]
  exact bern_le hg.le hg' fun _ _ => flag_nonneg _

theorem score_le (hs : 3 ≤ s) : scoreCeiling s b.v b.ell ≤ odds s*b.ell := by
  have hg := (probs hs).1
  have hc := odds_pos hs
  have hr := rho_pos hs
  have hl := b.ell_pos
  have hd : 0 ≤ 1-p s^2 := sub_nonneg.mpr (pow_le_one₀ hg.le (conditional_bias hs).2.2.2.2)
  unfold scoreCeiling
  linarith only [mul_le_mul_of_nonneg_left (b.v_range hs).2 hd,
    mul_le_mul_of_nonneg_right (second_le hs) hl.le,
    mul_nonneg (mul_nonneg hc.le hr.le) hl.le, mul_nonneg hg.le (sq_nonneg (rho s*b.ell))]

end Chain
end
end FixT
