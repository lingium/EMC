module

public import FixT.BlockScore

/-! Limiting constraints on the coordinate of maximal downward influence. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {s : ℕ} {V : Edge} {T : Table} {i : ℕ}

theorem Table.coarse_score (hs : 8 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    odds s * (T.downSize s V i*(1-T.eta (s+1) V i-p s/6) + 3/2*T.joint s V i)
      ≤ T.weightedScore s V := by
  have hs' : 3 ≤ s := by omega
  have h₁ := marked_score hs' hu ht hi hd
  have h₂ := marked_positive hs hd
  have h₃ := negative_loss hs' ht hi
  dsimp only at h₁ h₂ h₃
  rw [chi_quarter hs] at h₃
  have hc := (odds_wide hs).1
  have hp := (probs hs').1
  have he := (T.section_probs hs' V i).2.1
  have hm := (T.downSize_bounds hs' V i).1
  have hh : (1-p s^2)*T.downSize s V i*((1-p s^2)*odds s*T.eta (s+1) V i+p s/4) ≤
      T.downSize s V i*(odds s*T.eta (s+1) V i+odds s*p s/6) := by
    have hu' : 0 ≤ 1-p s^2 := sub_nonneg.mpr (pow_le_one₀ hp.le (conditional_bias hs').2.2.2.2)
    have hc' := odds_pos hs'
    apply mul_le_mul _ _ (by positivity) hm
    · exact mul_le_of_le_one_left hm (by nlinarith [sq_nonneg (p s)])
    · linarith only [mul_le_mul_of_nonneg_right hc hp.le,
        mul_nonneg (mul_nonneg (sq_nonneg (p s)) hc'.le) he,hp]
  have hb := h₃.trans hh
  unfold Table.downSize at hb ⊢
  linarith only [h₁,h₂,hb]

namespace Chain
variable {b : Chain s}

structure Peak (b : Chain s) where
  idx : ℕ → ℕ
  β : ℝ
  η : ℝ
  marked : b.marked idx
  high : Converges (fun n => (b.T n).beta (s+1) (b.V n) (idx n)) β
  low : Converges (fun n => (b.T n).eta (s+1) (b.V n) (idx n)) η
  beta_nonneg : 0 ≤ β
  eta_nonneg : 0 ≤ η

theorem has_peak (hs : 3 ≤ s) (hm : 0 < b.m) : Nonempty (Peak b) := by
  obtain ⟨i,hi⟩ := b.mark hs hm
  obtain ⟨β,hb,h₁⟩ := unit_limit (f := fun n => (b.T n).beta (s+1) (b.V n) (i n))
    (fun n => ((b.T n).section_probs hs (b.V n) (i n)).1)
  obtain ⟨η,he,h₂⟩ := unit_limit (f := fun n => (b.T n).eta (s+1) (b.V n) (i n))
    (fun n => ((b.T n).section_probs hs (b.V n) (i n)).2)
  exact ⟨⟨i,β,η,hi,h₁,h₂,hb.1,he.1⟩⟩

namespace Peak
variable (k : Peak b)

theorem identity (hs : 3 ≤ s) : b.m = k.β + odds s*k.η :=
  tendsto_nhds_unique (b.peak_limit hs).1
    ((k.high.add (k.low.const_mul (odds s))).congr' (k.marked.mono fun _ h => h.2.2.symm))

theorem bounds (hs : 3 ≤ s) :
    k.η + p s*k.β ≤ b.a ∧ k.β ≤ x (s+1)*b.ell ∧
      odds (s+1)*p s*k.η ≤ k.β ∧ (1+p s)*odds s*k.η ≤ b.m := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  refine ⟨le_of_tendsto_of_tendsto (k.low.add (k.high.const_mul (p s))) b.middle_limit
    (k.marked.mono fun n hn => Table.cost_middle hs hn.1 (b.standard n).extend),?_,?_,?_⟩
  · apply le_of_tendsto_of_tendsto k.high b.levels.1
    refine k.marked.mono fun n hn => sub_nonneg.mp ?_
    rw [← hn.2.1.keep_mean hs hn.1]
    exact (bern_const ..).ge.trans (bern_le hz.le hz'.le fun _ _ => flag_nonneg _)
  · have hh := le_of_tendsto_of_tendsto ((k.low.const_mul (odds (s+1)*p s)).sub k.high)
      b.vanishes (k.marked.mono fun n hn => b.delete n _ hn.1 hn.2.1)
    exact sub_nonpos.mp hh
  · have hh := le_of_tendsto_of_tendsto (k.low.const_mul ((1+p s)*odds s))
      ((b.peak_limit hs).1.add b.vanishes)
      (k.marked.mono fun n hn => b.cap_at hs n hn.1 hn.2.1)
    rwa [add_zero] at hh

theorem joint_score (hs : 8 ≤ s) (hu : Upper s) :
    let κ := x (s+1)*b.ell+p s*k.β
    let ι := b.a-k.η-p s*k.β
    b.m*(1-k.η-p s/6) + 3/2*max 0 (κ*ι-p s*(1+p s)*Real.sqrt κ/4) ≤ b.ell := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨f,hf,hup⟩ := b.score_limit_bound hs'
  have hk := b.levels.1.add (k.high.const_mul (p s))
  have hi := (b.middle_limit.sub k.low).sub (k.high.const_mul (p s))
  have hq := (hk.mul hi).sub ((hk.sqrt.const_mul (p s*(1+p s))).div_const 4)
  have hl := (((b.peak_limit hs').1.mul ((k.low.const_sub 1).sub_const (p s/6))).add
    ((tendsto_const_nhds (x := (0:ℝ)) |>.max hq).const_mul (3/2))).const_mul (odds s)
  apply (mul_le_mul_iff_right₀ (odds_pos hs')).mp
  refine le_trans (le_of_tendsto_of_tendsto hl hf ?_) (b.score_le hs')
  filter_upwards [k.marked] with n hn
  obtain ⟨hi',hd,he⟩ := hn
  apply le_trans _ (hup n)
  apply le_trans _ (Table.coarse_score hs hu (b.standard n) hi' hd)
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (max_le (Table.joint_bounds hs' (b.standard n) hi' hd).1 (Table.joint_bounds hs' (b.standard n) hi' hd).2) (by norm_num))) (odds_pos hs').le

end Peak
end Chain
end
end FixT
