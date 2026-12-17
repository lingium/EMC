module

public import FixT.TruncManyDeficit
public import FixT.SpreadInput
public import FixT.PositiveRate

/-! The finite truncation estimates on a selected sequence of tables.
All scalar limits are taken along the same ultrafilter. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology

namespace FixT.Trunc
noncomputable section

variable {s : ℕ}

theorem unit_lower (hs : 3 ≤ s) : 9/10 < unit s := by
  rcases le_or_gt 7 s with h|h
  · linarith only [(many_unit h).1]
  interval_cases s <;> norm_num [unit,rho,baseMass,x,q,odds,p]

theorem unit_pos (hs : 3 ≤ s) : 0 < unit s := by linarith only [unit_lower hs]
theorem unit_le (hs : 3 ≤ s) : unit s ≤ 1 := by
  unfold unit
  linarith only [mul_pos (probs hs).1 (rho_pos hs)]

theorem raw_cap {V : Edge} {i : ℕ} (hs : 3 ≤ s) (hi : i ∈ V) (T : Table) :
    Cube.slope (p (s+1)) V (T.J s) i ≤ 1-T.meanJ s V := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have h : bern (p (s+1)) (V.erase i) (fun A => T.J s (insert i A)) ≤ 1 := by
    refine le_trans ?_ (bern_one (p (s+1)) (V.erase i)).le
    exact bern_le hz.le hz'.le fun A _ => (sub_le_self _ (mul_nonneg (odds_pos hs).le
      (flag_nonneg _))).trans (flag_le_one _)
  rw [Table.section_mean hi] at h
  exact le_sub_iff_add_le'.mpr h

end
end FixT.Trunc

namespace FixT.Chain
open FixT.Trunc
noncomputable section
variable {s : ℕ} (b : Chain s)

def normSlope (n : ℕ) := weights (b.T n) s (b.V n) (Trunc.unit s)
def negAt (n : ℕ) := negative (p s) (b.V n) (b.rawSlope n)
def negEnergy := along.limUnder b.negAt
def y := (Trunc.unit s)⁻¹^2*b.v
def ν := (Trunc.unit s)⁻¹^2*b.negEnergy
def L := envelope s b.a b.ν
def LAt (n : ℕ) := envelope s
  (prob (s+1) (b.V n) (b.T n).middleRow + p s*b.error n)
  ((Trunc.unit s)⁻¹^2*b.negAt n)

theorem y_eq (hs : 3 ≤ s) : Trunc.unit s^2*b.y = b.v := by
  have := unit_pos hs
  rw [y,inv_pow,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem ν_eq (hs : 3 ≤ s) : Trunc.unit s^2*b.ν = b.negEnergy := by
  have := unit_pos hs
  rw [ν,inv_pow,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem y_limit (hs : 3 ≤ s) :
    Converges (fun n => Trunc.variance (p s) (b.V n) (b.normSlope n)) b.y :=
  ((b.v_limit hs).const_mul ((Trunc.unit s)⁻¹^2)).congr'
    (Eventually.of_forall fun _ => (weights_var hs ..).symm)

theorem neg_bounds (hs : 3 ≤ s) (n : ℕ) :
    0 ≤ b.negAt n ∧ b.negAt n ≤ (b.T n).linearEnergy s (b.V n) := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  rw [Table.linearEnergy,energy_sum hz hz' he]
  refine ⟨mul_nonneg hg.le (sum_nonneg fun _ _ => sq_nonneg _),
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hg.le⟩
  unfold rawSlope
  rcases le_total (Cube.slope (p (s+1)) (b.V n) ((b.T n).J s) i) 0 with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]; simp [sq_nonneg]

theorem neg_limit (hs : 3 ≤ s) : Converges b.negAt b.negEnergy := by
  have he := (b.v_limit hs).eventually_lt_const (show b.v < b.v+1 by linarith)
  obtain ⟨n,_,hn⟩ := bounded_limit (f := b.negAt) (a := 0) (b := b.v+1)
    (he.mono fun i hi => ⟨(b.neg_bounds hs i).1, (b.neg_bounds hs i).2.trans hi.le⟩)
  rw [negEnergy,hn.limUnder_eq]
  exact hn

theorem norm_neg (hs : 3 ≤ s) (n : ℕ) :
    negative (p s) (b.V n) (b.normSlope n) = (Trunc.unit s)⁻¹^2*b.negAt n := by
  have hp := unit_pos hs
  rw [negAt,negative,negative,mul_left_comm,mul_sum (a := (Trunc.unit s)⁻¹^2)]
  congr 1
  apply sum_congr rfl
  intro i _
  change min ((Trunc.unit s)⁻¹ * b.rawSlope n i) 0 ^2 = _
  rw [← mul_pow]
  rcases le_total (b.rawSlope n i) 0 with h|h
  · rw [min_eq_left h,min_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)]
  · rw [min_eq_right h,min_eq_right (mul_nonneg (by positivity) h),mul_zero]

theorem ν_limit (hs : 3 ≤ s) :
    Converges (fun n => negative (p s) (b.V n) (b.normSlope n)) b.ν :=
  ((b.neg_limit hs).const_mul ((Trunc.unit s)⁻¹^2)).congr'
    (Eventually.of_forall fun n => (b.norm_neg hs n).symm)

theorem L_limit (hs : 3 ≤ s) : Converges b.LAt b.L := by
  have hh := (b.middle_limit.add (b.vanishes.const_mul (p s)))
  rw [mul_zero,add_zero] at hh
  exact ((hh.const_mul (coeff₁ s)).const_add (coeff₀ s)).mul
    ((b.neg_limit hs).const_mul ((Trunc.unit s)⁻¹^2))

theorem slack_delete (hs : 3 ≤ s) (n : ℕ) {i : ℕ}
    (hi : i ∈ b.V n) (hd : (b.T n).Down (b.V n) i) :
    odds s*p s*(b.T n).eta (s+1) (b.V n) i ≤ (b.T n).beta (s+1) (b.V n) i + b.error n := by
  have he := ((b.T n).section_probs hs (b.V n) i).2.1
  linarith only [b.delete n i hi hd,mul_le_mul_of_nonneg_right (odds_strict hs).le
    (mul_nonneg (probs hs).1.le he)]

theorem mixed_at (hs : 3 ≤ s) (hu : Upper s) (n : ℕ) :
    -((Trunc.unit s)⁻¹^2 * (b.T n).mixed s (b.V n)) ≤ b.LAt n := by
  have hh := mixed_cap hs hu (b.standard n) (fun _ hi => b.slack_delete hs n hi)
  unfold LAt envelope negAt rawSlope
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ((Trunc.unit s)⁻¹))]

theorem initial (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10) :
    Initial s b.a b.y b.ν b.L := by
  have hn : 0 ≤ b.negEnergy := ge_of_tendsto (b.neg_limit hs)
    (Eventually.of_forall fun _ => (b.neg_bounds hs _).1)
  have hv := le_of_tendsto_of_tendsto (b.neg_limit hs) (b.v_limit hs)
    (Eventually.of_forall fun _ => (b.neg_bounds hs _).2)
  refine ⟨b.a_nonneg hs,ha.le,mul_nonneg (sq_nonneg _) hn,
    mul_le_mul_of_nonneg_left hv (sq_nonneg _),le_rfl,?_⟩
  let g := p s
  let C := odds s
  let K := g*(1+g)/4+shiftPenalty g C 1
  have hL (n : ℕ) : -(b.T n).mixed s (b.V n) ≤ Trunc.unit s^2*b.LAt n := by
    have hp := unit_pos hs
    have hh := mul_le_mul_of_nonneg_left (b.mixed_at hs hu n) (sq_nonneg (Trunc.unit s))
    rwa [inv_pow,mul_neg,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul] at hh
  have h₁ := (((b.v_limit hs).const_mul 2).sub (b.levels.2.const_mul (1+C))).const_mul (1+g)
  have h₂ := ((b.mean_limit hs).const_mul (1/g-g)).mul
    ((b.v_limit hs).add (b.middle_limit.const_mul 2))
  have h₃ := (((b.v_limit hs).const_mul (1+g*C)).add ((b.L_limit hs).const_mul (Trunc.unit s^2))).add
    (b.middle_limit.mul_const K)
  have hh := le_of_tendsto_of_tendsto (h₁.add h₂) h₃ (Eventually.of_forall fun n => by
    have ht := shifted_variance hs hu (b.standard n) (le_refl 1)
    have hz := mul_nonneg (variance_coeff hs (le_refl 1)) (b.translated_pos hs n 1)
    dsimp only [g,C,K] at ht ⊢
    linarith only [ht,hz,hL n])
  have hg : 0 < g := (probs hs).1
  have hi : (1/g-g)*(p s*rho s*b.ell) = (1-g^2)*rho s*b.ell := by
    change (1/g-g)*(g*rho s*b.ell) = _
    field_simp
  have hb : (1+C)*(baseMass s*b.ell) = (1-g*rho s)*b.ell := by
    rw [rho,show p s = g from rfl,mul_div_cancel₀ _ hg.ne']
    unfold C;ring
  rw [hi,hb] at hh
  rw [b.y_eq hs]
  unfold mu firstRhs
  unfold K C g ell at hh
  linarith only [hh]

end
end FixT.Chain
