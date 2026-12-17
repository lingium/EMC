module

public import FixT.CapCombine

/-! Cap the low jump probability on the marked coordinate. -/

@[expose] public section
open Filter Topology Finset LargeKT LargeKT.Bridge FixT.Cube

namespace FixT
noncomputable section
variable {s : ℕ} {V : Edge} {T : Table} {i : ℕ}

theorem paid_score (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    let g := p s
    let C := odds s
    let m := T.downSize s V i
    C*m - (1-g^2)*m*((1-g^2)*C*T.eta (s+1) V i+chiMax s) ≤ T.weightedScore s V := by
  have h := Table.marked_score hs hu ht hi hd
  have h₁ := Table.negative_loss hs ht hi
  obtain ⟨hz,hz',_,hg,hg'⟩ := conditional_bias hs
  have hc := odds_pos hs
  have hp : 0 ≤ 1-2*p (s+1) := by
    have h' : p (s+1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 2 ≤ s+1 by omega))
    linarith
  have hgen (P Q : Edge → Prop) :
      0 ≤ pair (p (s+1)) (V.erase i) (fun A => flag (P A))
        (disjointAvg (p s) (V.erase i) (fun A => flag (Q A))) :=
    pair_nonneg hz.le hz'.le (fun _ _ => flag_nonneg _)
      (fun _ _ => (bern_const ..).ge.trans (bern_le hg.le hg' fun _ _ => flag_nonneg _))
  have h₂ : 0 ≤ pair (p (s+1)) (V.erase i) (T.keep i) (disjointAvg (p s) (V.erase i) T.mid) :=
    hgen _ _
  have h₃ : 0 ≤ pair (p (s+1)) (V.erase i) (T.falls i)
      (disjointAvg (p s) (V.erase i) (T.sameMid i)) := hgen _ _
  dsimp only [Table.downSize] at h h₁ ⊢
  linarith only [h,h₁,mul_nonneg (by positivity : 0 ≤ odds s+1) h₂,
    mul_nonneg (by linarith : 0 ≤ odds s+1-2*p (s+1)) h₃]

theorem fourth_chi (hs : 4 ≤ s) : chiMax s ≤ 1/5*p s*odds s := by
  have hs' : 3 ≤ s := by omega
  have hx : p (s+1) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 5 ≤ s+1 by omega))
  have hg := (probs hs').1
  have hc := odds_pos hs'
  have hC : 5/4 ≤ odds s := by
    have h₁ := (LogComparison.simple_ranges hs).1
    have hh : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
    linarith
  rw [chiMax]
  exact max_le (by gcongr) (by linarith [mul_le_mul_of_nonneg_left hC hg.le])

namespace Chain.Peak

variable {b : Chain s} (k : Peak b)

theorem lower_score (hs : 3 ≤ s) (hu : Upper s) :
    let g := p s
    let C := odds s
    C*b.m - (1-g^2)*b.m*((1-g^2)*C*k.η+chiMax s) ≤ scoreCeiling s b.v b.ell := by
  obtain ⟨f,hf,hup⟩ := b.score_limit_bound hs
  let d := 1-p s^2
  have hm := (b.peak_limit hs).1
  have hl := (hm.const_mul (odds s)).sub ((hm.const_mul d).mul
    ((k.low.const_mul (d*odds s)).add_const (chiMax s)))
  refine le_of_tendsto_of_tendsto hl hf ?_
  filter_upwards [k.marked] with n hi
  rw [hi.2.2]
  exact (paid_score hs hu (b.standard n) hi.1 hi.2.1).trans (hup n)

theorem eta_cap (hs : 4 ≤ s) (hu : Upper s) : k.η < 64/100 := by
  have hs' : 3 ≤ s := by omega
  have hg := (probs hs').1
  have hh : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hc := odds_pos hs'
  have hv := (k.lower_score hs' hu).trans (b.score_le hs')
  have hm := (b.peak_limit hs').2
  have hℓ := b.uniform_mass hs' hu
  obtain ⟨ha,_,_,hm'⟩ := k.bounds hs'
  have he : k.η ≤ 1-b.ell := by unfold ell; linarith [mul_nonneg hg.le k.beta_nonneg]
  by_contra! h
  have h₁ : 16/15 ≤ b.m := by
    linarith only [hm',mul_le_mul_of_nonneg_right (LogComparison.simple_ranges hs).2.2.2.2.1.le
      k.eta_nonneg,h]
  have h₂ : 1-(1-p s^2)^2*k.η ≥ b.ell+p s^2 := by
    have hh' : 1 ≤ (2-p s^2)*k.η := by
      have hiel : 31/16 ≤ 2-p s^2 := by nlinarith
      exact (by norm_num : (1:ℝ) ≤ 31/16*(64/100)).trans (mul_le_mul hiel h (by norm_num) (by linarith))
    linarith only [he,mul_le_mul_of_nonneg_left hh' (sq_nonneg (p s))]
  have h₃ : 0 ≤ 1-p s^2 := by nlinarith
  have h₄ : (1-p s^2)*chiMax s ≤ 1/5*p s*odds s := by
    exact (mul_le_mul_of_nonneg_left (fourth_chi hs) h₃).trans
      (mul_le_of_le_one_left (by positivity) (by nlinarith))
  have h₅ : b.m*(b.ell-1/100) ≤ b.ell := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hv,mul_le_mul_of_nonneg_left h₄ hm,
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg hc.le hm),
      mul_nonneg (sq_nonneg (p s-1/10)) (mul_nonneg hc.le hm)]
  linarith only [h₅,hℓ,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ b.ell-1/100 by linarith)]

end Chain.Peak
end
end FixT
