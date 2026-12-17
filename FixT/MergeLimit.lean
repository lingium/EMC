module

public import FixT.Chain

/-! For pairs of original coordinates the same scalar bias error bounds the
entire sum of squares. This avoids multiplying a pointwise error by the dimension. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

variable {V U S : Edge} {t : ℕ} {T : Table} {P : Edge → Prop}

theorem Cube.chi_restrict (hs : S ⊆ V) (z : ℝ) (A : Edge) :
    chi z S (A ∩ V) = chi z S A := by
  exact prod_congr rfl fun i hi => by simp [bit,hs hi]

theorem gate_coeff (hd : Disjoint V U) (hs : S ⊆ V) (P : Edge → Prop) (T : Table)
    (t : ℕ) (c r : ℝ) :
    let θ := prob t U P
    coeff (p t) (V ∪ U) ((T.gate V U P).tilt c) S =
      θ * coeff (p t) V (T.tilt r) S +
        (θ*r-c)*coeff (p t) V (fun A => flag (T.zero A)) S := by
  let D := fun A => flag (T.zero A)
  let K := fun A => flag (T.K A)
  have hK : coeff (p t) (V ∪ U) (fun A => flag ((T.gate V U P).K A)) S =
      coeff (p t) V K S * prob t U P := by
    unfold coeff prob
    rw [← bern_union_product hd]
    apply bern_congr
    intro A _
    simp only [K,Table.gate,flag_and,chi_restrict hs]
    ring
  have hD : coeff (p t) (V ∪ U) (fun A => flag ((T.gate V U P).zero A)) S =
      coeff (p t) V D S := by
    unfold coeff
    rw [← bern_marginal (show V ⊆ V ∪ U from subset_union_left)]
    exact bern_congr fun A _ => by rw [chi_restrict hs]; rfl
  unfold Table.tilt
  dsimp only
  rw [coeff_sub,coeff_mul,coeff_sub,coeff_mul,hK,hD]
  unfold D K
  ring

def MarkedPair (V : Edge) (T : Table) (S : Edge) :=
  ∃ i ∈ V, ∃ j ∈ V, i ≠ j ∧ T.Up V i ∧ S = {i,j}

noncomputable def pairLoss (t : ℕ) (V U : Edge) (T : Table) (P : Edge → Prop) : ℝ := by
  classical
  exact ∑ S ∈ V.powerset.filter (MarkedPair V T),
    (max 0 (coeff (p t) (V ∪ U) ((T.gate V U P).tilt (odds t)) S))^2

theorem pairLoss_nonneg (t : ℕ) (V U : Edge) (T : Table) (P : Edge → Prop) :
    0 ≤ pairLoss t V U T P := sum_nonneg fun _ _ => sq_nonneg _

theorem pairLoss_bound (ht : 3 ≤ t) (ho : Optimum t V T) (hd : Disjoint V U)
    (P : Edge → Prop) :
    pairLoss t V U T P ≤ (prob t U P*ratio t V T - odds t)^2 := by
  classical
  let f := fun A => flag (T.zero A)
  let δ := prob t U P * ratio t V T - odds t
  let E := V.powerset.filter (MarkedPair V T)
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hp' : p t < 1 := by linarith
  have hf : pair (p t) V f f = prob t V T.zero := by
    exact bern_congr fun A _ => by unfold f flag; split <;> norm_num
  have hall : ∑ S ∈ E, coeff (p t) V f S ^ 2 ≤ 1 := by
    have hh := (prob_bounds ht V T.zero).2
    rw [← hf,parseval hp hp'] at hh
    simp only [← sq] at hh
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)).trans hh
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg δ) hall)
  rw [mul_sum]
  unfold pairLoss
  apply sum_le_sum
  intro S hS
  obtain ⟨hs,i,hi,j,hj,hne,hu,rfl⟩ := mem_filter.mp hS
  rw [gate_coeff hd (mem_powerset.mp hs) P T t (odds t) (ratio t V T)]
  have hneg := mul_nonpos_of_nonneg_of_nonpos (prob_bounds ht U P).1 (ho.merge ht hi hj hne hu)
  rw [← mul_pow,← sq_abs (δ * _)]
  apply pow_le_pow_left₀ (le_max_left ..)
  exact max_le (abs_nonneg _) ((add_le_of_nonpos_left hneg).trans (le_abs_self _))

theorem Extremal.pairLoss_zero (ht : 3 ≤ t) (h : ¬ Upper t) (e : Extremal t) :
    Converges (fun n => pairLoss t (e.ground n) (e.aux n) (e.original n) (e.event n)) 0 := by
  have hpos := (zero_lt_one.trans (odds_gt_one ht)).trans (best_gt ht h)
  have hh := (((e.adjusted.mul e.optimal).sub_const (odds t)).pow 2)
  rw [div_mul_cancel₀ _ hpos.ne',sub_self,zero_pow (by decide : 2 ≠ 0)] at hh
  exact squeeze_zero (fun _ => pairLoss_nonneg ..)
    (fun n => pairLoss_bound ht (e.opt n) (e.disjoint n) (e.event n)) hh

end
end FixT
