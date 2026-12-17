module

public import FixT.MarkedScore

/-! The marked score, from above by its spectrum and from below by the middle level. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube

namespace FixT
noncomputable section
variable {z g : ℝ} {s : ℕ} {V : Edge} {T : Table}

theorem mixed_refinement (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 < g) (hg' : g ≤ 1) (V : Edge) (f : Edge → ℝ) :
    pair z V f (response g V f) ≤
      (1-g^2)*energy z V f + g^2*pair z V f f - (bern z V f)^2/g := by
  have heq : (bern z V f)^2/g =
      ∑ S ∈ V.powerset, if #S = 0 then (coeff z V f S)^2/g else 0 := by simp
  rw [energy_eq hz hz',heq,parseval hz hz',parseval hz hz',mul_sum,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_le_sum fun S hs => ?_
  rw [coeff_response hz hz' he (mem_powerset.mp hs)]
  split_ifs
  · omega
  · rw [sub_zero]
    simpa only [ite_eq_left (by assumption : #S = 1)] using mixed_mode hg hg' #S (coeff z V f S)
  · rw [factor,show #S = 0 by assumption,pow_zero,div_neg,one_div]
    simp only [div_eq_mul_inv]
    linarith only [mul_nonneg (sq_nonneg g) (sq_nonneg (coeff z V f S))]
  · rw [sub_zero]
    simpa only [ite_eq_right (by assumption : ¬ #S = 1)] using mixed_mode hg hg' #S (coeff z V f S)

theorem Table.weighted_upper (hs : 3 ≤ s) (T : Table) (V : Edge) :
    T.weightedScore s V ≤ (1-p s^2)*T.linearEnergy s V + p s^2*T.secondMoment s V -
      (odds s*T.meanJ s V + T.meanJ s V^2)/p s := by
  obtain ⟨hz,hz',hg,hgp,hgu⟩ := conditional_bias hs
  have hh := mixed_refinement hz hz' hg hgp hgu V (T.J s)
  have he : T.weightedScore s V = odds s * bern (p (s+1)) V (T.Z s V) +
      pair (p (s+1)) V (T.J s) (T.Z s V) := by
    simp only [weightedScore,pair,add_mul,bern_add,bern_mul]
  rw [he,T.mean_Z hs]
  change _ + pair _ _ _ (response (p s) V (T.J s)) ≤ _
  unfold linearEnergy secondMoment meanJ
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem Table.weighted_lower (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) :
    (1+odds s)*pair (p (s+1)) V (fun A => flag (T.K A)) (disjointAvg (p s) V T.mid) ≤
      T.weightedScore s V := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  rw [weightedScore,pair,pair,← bern_mul]
  apply bern_le hz.le hz'.le
  intro A ha
  have hc := odds_pos hs
  by_cases hk : T.K A
  · have hj : T.J s A = 1 := by simp [J,Table.zero,hk,ht.nested _ ha hk,flag]
    simp only [flag_of _ hk,one_mul,hj,add_comm (1:ℝ)]
    exact mul_le_mul_of_nonneg_left (Z_middle hs hu ht ha hk) (by positivity)
  by_cases hb : T.B A
  · simp [J,Table.zero,hk,hb,flag]
    exact mul_nonneg hc.le (z_nonneg hs hu ht.legal ht.nested ha hb)
  simp [J,Table.zero,hk,hb,flag]

theorem Table.joint_middle (hs : 3 ≤ s) (ht : Standard (s+1) V T) :
    let κ := prob (s+1) V T.K
    let δ := prob (s+1) V T.zero
    let g := p s
    κ*(1-κ-δ-g^2) - g*(1+g)*δ/4 ≤
      pair (p (s+1)) V (fun A => flag (T.K A)) (disjointAvg (p s) V T.mid) := by
  let K := fun A => flag (T.K A)
  let D := fun A => flag (T.zero A)
  let z := p (s+1)
  let g := p s
  obtain ⟨hz,hz',he,hgp,hgu⟩ := conditional_bias hs
  have hf (f : Edge → Prop) :
      pair z V (fun A => flag (f A)) (fun A => flag (f A)) = prob (s+1) V f := by
    exact bern_congr fun A _ => by by_cases h : f A <;> simp [flag,h]
  have hd : pair z V D K = 0 := by
    refine (bern_congr ?_).trans (bern_const ..)
    intro A ha
    by_cases h : T.K A <;> simp [K,D,Table.zero,flag,h,show T.K A → T.B A from ht.nested _ ha]
  have hsum : pair z V K (disjointAvg g V T.mid) =
      bern z V K - pair z V K (disjointAvg g V K) - pair z V D (disjointAvg g V K) := by
    rw [← self_adjoint hz hz' he V K D]
    unfold pair disjointAvg
    rw [← bern_sub,← bern_sub]
    apply bern_congr
    intro A _
    conv_rhs => lhs; lhs; rw [← mul_one (K A)]
    rw [← mul_sub,← mul_sub, ← bern_one g (V \ A),← bern_sub,← bern_sub]
    apply congrArg (K A * ·)
    apply bern_congr
    intro X hx
    have hn := ht.nested X (hx.trans (sdiff_subset ..))
    by_cases hk : T.K X
    · simp [K,D,mid,middleRow,Table.zero,flag,hk,hn hk]
    by_cases hb : T.B X <;> simp [K,D,mid,middleRow,Table.zero,flag,hk,hb]
  have h := gap_square hz hz' he hgp.le hgu V D K (-1)
  have hk := (prob_bounds (by omega : 3 ≤ s+1) V T.K).1
  have hδ := (prob_bounds (by omega : 3 ≤ s+1) V T.zero).1
  unfold gapForm variance at h
  rw [hd,show pair z V K K = _ from hf T.K,show pair z V D D = _ from hf T.zero] at h
  change bern z V K * (1 - bern z V K - bern z V D - g^2) - g*(1+g)*bern z V D/4 ≤
    pair z V K (disjointAvg g V T.mid)
  rw [hsum]
  change 0 ≤ bern z V K at hk
  change 0 ≤ bern z V D at hδ
  change 0 < g at hgp
  unfold prob at h
  dsimp only [K,D,z,g] at *
  linarith only [h,mul_nonneg (sq_nonneg (p s)) (sq_nonneg (bern (p (s+1)) V (fun A => flag (T.K A)))),
    mul_nonneg (sq_nonneg (p s)) (mul_nonneg hk hδ),
    mul_nonneg (show 0 ≤ p s*(1+p s) by positivity)
      (sq_nonneg (bern (p (s+1)) V (fun A => flag (T.zero A))))]

end
end FixT
