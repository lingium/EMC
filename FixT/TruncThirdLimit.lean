module

public import FixT.TruncMaxLimit

/-! Normalized third moment of the positive coefficients on a chain. -/

@[expose] public section
open Filter Topology Finset FixT.Trunc
namespace FixT.Chain
noncomputable section

variable {s : ℕ} (b : Chain s)

def thirdAt (n : ℕ) := third (p s) (b.V n) (b.normSlope n)
def thirdLimit := along.limUnder b.thirdAt

theorem third_limit (hs : 3 ≤ s) (hu : Upper s) (ha : b.a < 1/10) (hm : b.m < 1/4) :
    Converges b.thirdAt b.thirdLimit := by
  have he := (b.y_limit hs).eventually_lt_const (show b.y < b.y+1 by linarith)
  have hb : ∀ᶠ n in along, b.thirdAt n ∈ Set.Icc 0 (b.y+1) := by
    filter_upwards [he,b.norm_range hs hu ha hm] with n hn hr
    have hp := (probs hs).1
    refine ⟨mul_nonneg hp.le (sum_nonneg fun _ _ => pow_nonneg (le_max_right ..) _),
      le_trans ?_ hn.le⟩
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply sum_le_sum
    intro i hi
    rcases le_total (b.normSlope n i) 0 with h|h
    · rw [max_eq_right h,zero_pow (by decide : 3 ≠ 0)]; exact sq_nonneg _
    rw [max_eq_left h,pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (abs_le.mp (hr i hi).1).2
  obtain ⟨r,_,h⟩ := bounded_limit hb
  rw [thirdLimit,h.limUnder_eq]
  exact h

end
end FixT.Chain
