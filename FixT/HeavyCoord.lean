module

public import FixT.HeavyCoordLimit
public import FixT.HeavyCoordDown

/-! The complete two-sign coordinate estimate for the marked case. -/

@[expose] public section
open Filter
namespace FixT.Heavy

theorem local_limit {s : ℕ} (b : Chain s) (hs : 3 ≤ s) (hu : Upper s)
    (h : (input s).Checked) (hmerge : b.Merged) (hm : 1/4 ≤ b.m)
    (ha : (input s).aL ≤ b.a) (ha' : b.a ≤ (input s).aH)
    (hη : ∀ {i} (k : Falling b i), k.η ≤ (input s).eta ∧
      (input s).aHat*k.η ≤ b.a*(input s).eta) :
    let W := input s
    W.params.LocalLimit b W.r 0 (W.price b.a) (W.price b.a-W.offset b.a) 0 0 := by
  intro W ε hε
  filter_upwards [positive_uniform hs hu h hmerge hm ha ha' ε hε,
    negative_uniform hs hu h hm hη ε hε] with n hp hn i hi
  rw [zero_mul,sub_zero]
  exact ⟨hp i hi,hn i hi⟩

end FixT.Heavy
