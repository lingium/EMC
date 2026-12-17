module

public import FixT.TruncInitial
public import FixT.TruncMany

/-! Uniform coefficient bounds and clipping along a chain. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology FixT.Trunc
namespace FixT.Chain
noncomputable section
variable {s : ℕ} (b : Chain s)

def maxAt (n : ℕ) :=
  if h : (b.V n).Nonempty then max 0 ((b.V n).sup' h (b.rawSlope n)) else 0

def posMax := along.limUnder b.maxAt

theorem maxAt_cases (n : ℕ) :
    b.maxAt n = 0 ∨ ∃ i ∈ b.V n, 0 < b.rawSlope n i ∧ b.maxAt n = b.rawSlope n i := by
  rw [maxAt]
  split
  · rename_i h
    obtain ⟨i,hi,hmax⟩ := exists_mem_eq_sup' h (b.rawSlope n)
    rw [hmax]
    rcases le_or_gt (b.rawSlope n i) 0 with hi'|hi'
    · exact .inl (max_eq_left hi')
    · exact .inr ⟨i,hi,hi',max_eq_right hi'.le⟩
  exact .inl rfl

theorem maxAt_le (n : ℕ) {i : ℕ} (hi : i ∈ b.V n) : b.rawSlope n i ≤ b.maxAt n := by
  rw [maxAt,dite_eq_left (show (b.V n).Nonempty from ⟨i,hi⟩)]
  exact (le_sup' (b.rawSlope n) hi).trans (le_max_right ..)

theorem peak_fall (hs : 3 ≤ s) (hu : Upper s) (n : ℕ) :
    (b.peakAt n = 0 ∨ ∃ i ∈ b.V n, b.peakAt n = fall s (b.V n) (b.T n) i) ∧
    ∀ i ∈ b.V n, fall s (b.V n) (b.T n) i ≤ b.peakAt n := by
  have he (i) (hi : (b.T n).Down (b.V n) i) :
      fall s (b.V n) (b.T n) i = (b.T n).downSize s (b.V n) i := by
    have h₁ : b.rawSlope n i = -(b.T n).downSize s (b.V n) i := hi.weight (by omega) _
    change max (-b.rawSlope n i) 0 = _
    rw [h₁,neg_neg,max_eq_left ((b.T n).downSize_bounds hs (b.V n) i).1]
  have hmax : b.peakAt n = 0 ∨ ∃ i ∈ b.V n, b.peakAt n = fall s (b.V n) (b.T n) i := by
    rcases (b.T n).peak_cases s (b.V n) with h|⟨i,hi,hd,h⟩
    · exact .inl h
    · exact .inr ⟨i,hi,h.trans (he i hd).symm⟩
  refine ⟨hmax,fun i hi => ?_⟩
  rcases (b.standard n).unate i hi with hup|hd
  · rw [up_zero hs hu (b.standard n) hi hup]
    rcases hmax with h|⟨j,_,h⟩ <;> rw [h]
    exact fall_nonneg ..
  rw [he i hd]
  exact Table.peak_max hi hd _

theorem mean_ready (hs : 3 ≤ s) (ha : b.a < 1/10) :
    ∀ᶠ n in along, 0 ≤ (b.T n).meanJ s (b.V n) ∧
      1-(b.T n).meanJ s (b.V n) ≤ Trunc.unit s := by
  have hp := mul_pos (probs hs).1 (rho_pos hs)
  have hh : 9/10*(p s*rho s) < p s*rho s*b.ell := by
    unfold ell
    linarith only [mul_lt_mul_of_pos_left ha hp]
  filter_upwards [(b.mean_limit hs).eventually_const_lt hh] with n hn
  unfold Trunc.unit
  constructor <;> linarith

theorem max_bounds (hs : 3 ≤ s) (ha : b.a < 1/10) :
    ∀ᶠ n in along, b.maxAt n ∈ Set.Icc (0 : ℝ) (Trunc.unit s) := by
  filter_upwards [b.mean_ready hs ha] with n hn
  rcases b.maxAt_cases n with h|⟨i,hi,hp,h⟩
  · rw [h]; exact ⟨le_rfl,(unit_pos hs).le⟩
  · rw [h]; exact ⟨hp.le,(raw_cap hs hi (b.T n)).trans hn.2⟩

theorem max_limit (hs : 3 ≤ s) (ha : b.a < 1/10) :
    Converges b.maxAt b.posMax ∧ 0 ≤ b.posMax ∧ b.posMax ≤ Trunc.unit s := by
  obtain ⟨v,hv,h⟩ := bounded_limit (b.max_bounds hs ha)
  rw [posMax,h.limUnder_eq]
  exact ⟨h,hv⟩

theorem norm_range (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4) :
    ∀ᶠ n in along, ∀ i ∈ b.V n,
      |b.normSlope n i| ≤ 1 ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1/2 → -1 ≤ (1+h)*b.normSlope n i := by
  have hp := unit_pos hs
  filter_upwards [(b.peak_limit hs).1.eventually_lt_const hm,b.max_bounds hs ha] with n hn hh i hi
  have hl : -1/4 ≤ b.rawSlope n i := by
    have he : -b.rawSlope n i ≤ b.peakAt n :=
      (le_max_left ..).trans ((b.peak_fall hs hu n).2 i hi)
    linarith
  have h₁ : -1/3 ≤ b.normSlope n i := by
    change -1/3 ≤ (Trunc.unit s)⁻¹*b.rawSlope n i
    rw [le_inv_mul_iff₀ hp]
    linarith only [hl,unit_lower hs]
  have h₂ : b.normSlope n i ≤ 1 := by
    change (Trunc.unit s)⁻¹*b.rawSlope n i ≤ 1
    rw [inv_mul_le_iff₀ hp,mul_one]
    exact (b.maxAt_le n hi).trans hh.2
  refine ⟨abs_le.mpr ⟨by linarith,h₂⟩,?_⟩
  intro h hh₀ hh₁
  linarith only [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1+h),hh₁]

theorem error_limit (_hs : 3 ≤ s) (hm : b.MergeSmall) {i : ℕ → ℕ}
    (hi : ∀ᶠ n in along, i n ∈ b.V n ∧ 1/2 ≤ b.rawSlope n (i n)) :
    Converges (fun n => ∑ j ∈ (b.V n).erase (i n), Trunc.error s (b.V n) (b.T n) (i n) j ^2) 0 := by
  have he : Converges (fun n => b.pairRow n (i n)) 0 := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (sum_nonneg fun _ _ => sq_nonneg _)
    intro a ha
    filter_upwards [hi,hm (a/2) (by positivity)] with n hn hh
    exact (hh _ hn.1 hn.2).trans_lt (half_lt_self ha)
  let c := (1-p (s+1))/p (s+1)
  have hl := he.const_mul (c^2)
  rw [mul_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  rw [pairRow,mul_sum, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold Trunc.error rawSlope c
  split <;> simp [max_comm,mul_pow]

end
end FixT.Chain
