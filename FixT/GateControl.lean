module

public import FixT.UpperSequence

/-! The comparison under any change of the original coordinates has
a single error, independent of the cardinality of the new ground. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {V U : Edge} {P : Edge → Prop} {T : Table} {s t i : ℕ}

theorem Table.delete_nested (hn : Below V T.K T.B) (_hi : i ∈ V)
    (hd : T.Down V i) : Below (V.erase i) (T.delete i).K (T.delete i).B := by
  intro A ha hk
  have hs := ha.trans (erase_subset ..)
  exact hn A hs ((hd A hs).2 hk)

theorem delete_legal (h : T.Legal V t) (hn : Below V T.K T.B) (hi : i ∈ V)
    (hd : T.Down V i) : (T.delete i).Legal (V.erase i) t := by
  apply Table.Legal.delete (notMem_erase i V)
  · rwa [insert_erase hi]
  · rwa [insert_erase hi]
  · rwa [insert_erase hi]

theorem Table.value_gain (ht : 3 ≤ t) (T : Table) (V : Edge) :
    T.value t V - x t = (1-x t)*bern (p t) V (T.tilt (odds t)) := by
  have hx : 0 < 1-x t := by linarith [(phase_bounds ht).2,(probs ht).2.2,(probs ht).1]
  rw [Table.value,tilt_mean,odds]
  field_simp
  ring

theorem Table.Down.delete_value (hs : 3 ≤ s) (hd : T.Down V i) (hi : i ∈ V) :
    (T.delete i).value (s+1) (V.erase i) = T.value (s+1) V +
      (1-x (s+1))*(odds (s+1)*p s*T.eta (s+1) V i - T.beta (s+1) V i) := by
  have ht : 3 ≤ s+1 := by omega
  rw [← hd.delete_gain hs hi,mul_sub,← Table.value_gain ht,← Table.value_gain ht]
  ring

theorem gate_delete (hd : Disjoint V U) (hi : i ∈ V) (t : ℕ) (P : Edge → Prop) (T : Table) :
    ((T.gate V U P).delete i).value t ((V ∪ U).erase i) =
    ((T.delete i).gate (V.erase i) U P).value t (V.erase i ∪ U) := by
  have hi' := disjoint_left.mp hd hi
  have he : (V ∪ U).erase i = V.erase i ∪ U := by ext; simp; grind
  rw [he,Table.value,Table.value]
  have hp (A : Edge) (ha : A ⊆ V.erase i ∪ U) : A ∩ V = A ∩ V.erase i := by
    have hna : i ∉ A := fun hm => (mem_union.mp (ha hm)).elim (notMem_erase i V) hi'
    ext
    simp only [mem_inter,mem_erase]
    grind
  have hb : prob t (V.erase i ∪ U) ((T.gate V U P).delete i).B =
      prob t (V.erase i ∪ U) ((T.delete i).gate (V.erase i) U P).B := by
    exact bern_congr fun A ha => by simp only [Table.gate,Table.delete,hp A ha]
  have hk : prob t (V.erase i ∪ U) ((T.gate V U P).delete i).K =
      prob t (V.erase i ∪ U) ((T.delete i).gate (V.erase i) U P).K := by
    exact bern_congr fun A ha => by
      simp only [Table.gate,Table.delete,insert_inter_of_mem hi,insert_inter_of_notMem hi',hp A ha]
  rw [hb,hk]

namespace Extremal
variable (e : Extremal t)

def slack (n : ℕ) := (1-x t) * |prob t (e.aux n) (e.event n) * bestRatio t - odds t|

theorem slack_zero (ht : 3 ≤ t) (h : ¬ Upper t) : Converges e.slack 0 := by
  have hp : 0 < bestRatio t := (zero_lt_one.trans (odds_gt_one ht)).trans (best_gt ht h)
  have hh := (((e.adjusted.mul_const (bestRatio t)).sub_const (odds t)).abs).const_mul (1-x t)
  rw [div_mul_cancel₀ _ hp.ne',sub_self,abs_zero,mul_zero] at hh
  exact hh

theorem compare (ht : 3 ≤ t) (h : ¬ Upper t) (n : ℕ) {W : Edge} {R : Table}
    (hd : Disjoint W (e.aux n)) (hl : R.Legal W t) (hn : Below W R.K R.B) :
    (R.gate W (e.aux n) (e.event n)).value t (W ∪ e.aux n) ≤ x t + e.slack n := by
  let θ := prob t (e.aux n) (e.event n)
  have hp : 0 < bestRatio t := (zero_lt_one.trans (odds_gt_one ht)).trans (best_gt ht h)
  have hm := best_bound ht hl hn hp.le
  rw [tilt_mean,← Table.zero_mass,sub_nonpos] at hm
  have hx : 0 < 1-x t := by linarith [(phase_bounds ht).2,(probs ht).2.2,(probs ht).1]
  have hθ : 0 ≤ θ := (prob_bounds ht _ _).1
  have hz := prob_bounds ht W R.zero
  have h₀ : θ*prob t W R.K - odds t*prob t W R.zero ≤ |θ*bestRatio t-odds t| := by
    have hh := mul_le_mul_of_nonneg_right (le_abs_self (θ*bestRatio t-odds t)) hz.1
    linarith only [hh,mul_le_mul_of_nonneg_left hm hθ,
      mul_le_of_le_one_right (abs_nonneg (θ*bestRatio t-odds t)) hz.2]
  rw [gate_value hd,add_le_add_iff_left]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀ hx.le)
  unfold θ
  rw [mul_sub,← mul_assoc,← mul_assoc (1-x t) (odds t),odds,mul_div_cancel₀ _ hx.ne']

end Extremal
end
end FixT
