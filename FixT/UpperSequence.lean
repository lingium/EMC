module

public import FixT.Tribes
public import FixT.StarSequence

/-! If the extremal ratio exceeds the proposed odds, independent thinning
produces near-optimal tables with a positive limiting middle level. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

variable {s t : ℕ}

theorem ratio_gt {T : Table} {V : Edge} (ht : 3 ≤ t) (ho : Optimum t V T) (h : odds t < ratio t V T) :
    prob t V T.zero < prob t V T.K :=
  (one_mul _).symm.le.trans_lt ((lt_div_iff₀ ho.positive).mp ((odds_gt_one ht).trans h))

theorem best_gt (ht : 3 ≤ t) (h : ¬ Upper t) : odds t < bestRatio t := by
  obtain ⟨r,hr,hr'⟩ := ratio_of_failure ht h
  exact hr'.trans_le (le_csSup (ratios_bounded ht) hr)

structure Extremal (t : ℕ) where
  ground : ℕ → Edge
  original : ℕ → Table
  aux : ℕ → Edge
  event : ℕ → Edge → Prop
  opt : ∀ n, Optimum t (ground n) (original n)
  exceeds : ∀ n, odds t < ratio t (ground n) (original n)
  disjoint : ∀ n, Disjoint (ground n) (aux n)
  trigger : ∀ n, Trigger n (aux n) (event n)
  optimal : Converges (fun n => ratio t (ground n) (original n)) (bestRatio t)
  adjusted : Converges (fun n => prob t (aux n) (event n)) (odds t / bestRatio t)

theorem choose_extremal (ht : 3 ≤ t) (h : ¬ Upper t) : Nonempty (Extremal t) := by
  have hh := best_gt ht h
  have ho : 0 < odds t := zero_lt_one.trans (odds_gt_one ht)
  have hl := ho.trans hh
  obtain ⟨V,T,hv,htend⟩ := optima_sequence ht h
  obtain ⟨U,P,hp,ht'⟩ := trigger_sequence ht (div_pos ho hl) ((div_lt_one hl).mpr hh) V
  exact ⟨⟨V,T,U,P,fun n => (hv n).1,fun n => (hv n).2,fun n => (hp n).1,
    fun n => (hp n).2,htend,ht'⟩⟩

namespace Extremal
variable (e : Extremal t)

def V (n : ℕ) := e.ground n ∪ e.aux n
def T (n : ℕ) := (e.original n).gate (e.ground n) (e.aux n) (e.event n)

theorem standard (n : ℕ) : Standard t (e.V n) (e.T n) :=
  (e.opt n).toStandard.gate (e.disjoint n) (e.trigger n).1

def zeroMass (n : ℕ) := prob t (e.ground n) (e.original n).zero
def originalHigh (n : ℕ) := prob t (e.ground n) (e.original n).K

theorem masses (n : ℕ) :
    prob t (e.V n) (e.T n).K = e.originalHigh n * prob t (e.aux n) (e.event n) ∧
    prob t (e.V n) (e.T n).zero = e.zeroMass n :=
  ⟨(gate_prob (e.disjoint n) (e.original n) (e.event n) t).1,
    (gate_prob (e.disjoint n) (e.original n) (e.event n) t).2.2⟩

theorem high_limit {d : ℝ} (hd : Converges e.zeroMass d) :
    Converges e.originalHigh (bestRatio t*d) := by
  apply (e.optimal.mul hd).congr'
  refine Eventually.of_forall fun n => ?_
  exact div_mul_cancel₀ _ (e.opt n).positive.ne'

theorem zero_lower (hs : 3 ≤ s) (a : Extremal (s+1)) (n : ℕ) :
    p s/3 ≤ a.zeroMass n := by
  have h := ratio_gt (by omega) (a.opt n) (a.exceeds n)
  exact (a.opt n).legal.failure_gap hs (a.opt n).nested ((a.opt n).positive.trans h) h.le

theorem limits (hs : 3 ≤ s) (a : Extremal (s+1)) (h : ¬ Upper (s+1)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Converges (fun n => (a.T n).value (s+1) (a.V n)) (x (s+1)) ∧
      Converges (fun n => prob (s+1) (a.V n) (a.T n).B - prob (s+1) (a.V n) (a.T n).K) r := by
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨d,_,hd⟩ := unit_limit (f := a.zeroMass) (fun _ => prob_bounds ht _ _)
  have hpos : 0 < d := (div_pos (probs hs).1 (by norm_num : (0:ℝ)<3)).trans_le
    (ge_of_tendsto hd (Eventually.of_forall (a.zero_lower hs)))
  have hK := a.high_limit hd
  have hprob : bestRatio (s+1)*d + d ≤ 1 := by
    apply le_of_tendsto (hK.add hd)
    refine Eventually.of_forall fun n => ?_
    have hle := prob_mono ht (a.opt n).nested
    unfold originalHigh zeroMass
    rw [Table.zero_mass]
    linarith only [hle]
  have hgt := best_gt ht h
  have hp : 0 < odds (s+1) := zero_lt_one.trans (odds_gt_one ht)
  have hL := hp.trans hgt
  have hk' : Converges (fun n => prob (s+1) (a.V n) (a.T n).K) (odds (s+1)*d) := by
    have hh := hK.mul a.adjusted
    rw [show bestRatio (s+1)*d*(odds (s+1)/bestRatio (s+1)) = odds (s+1)*d by field_simp] at hh
    exact hh.congr' (Eventually.of_forall fun n => (a.masses n).1.symm)
  have hb : Converges (fun n => prob (s+1) (a.V n) (a.T n).B) (1-d) := by
    refine (hd.const_sub 1).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← (a.masses n).2,Table.zero_mass,sub_sub_cancel]
  refine ⟨1-d-odds (s+1)*d, by linarith [mul_lt_mul_of_pos_right hgt hpos],
    by linarith [mul_pos hp hpos], ?_, hb.sub hk'⟩
  have hq : 0 < 1-x (s+1) := by
    obtain ⟨hl,_,hh⟩ := probs ht
    linarith [(phase_bounds ht).2]
  have hh := hk'.add ((hb.sub hk').const_mul (x (s+1)))
  rw [show odds (s+1)*d + x (s+1)*(1-d-odds (s+1)*d) = x (s+1) by
    unfold odds; field_simp; ring] at hh
  exact hh

end Extremal
end
end FixT
