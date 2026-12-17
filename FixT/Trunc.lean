module

public import FixT.TruncSlopeLimit
public import FixT.WeightedTrunc

/-! Completion of the spread case using the two truncated second moments. -/

@[expose] public section

namespace FixT.Chain
open FixT.Trunc

theorem trunc_exclude {s : ℕ} (b : Chain s) (hs : 3 ≤ s) (hu : Upper s)
    (H : b.Heads) (he : b.MergeSmall) (ha : b.a < 1/10) (hm : b.m < 1/4) : False := by
  rcases le_or_gt 7 s with hs'|hs'
  · exact b.large_exclude hs' hu H he ha hm (b.many_weighted hs' hu ha hm he)
  have hf : s ≤ 6 := by omega
  have h := b.initial hs hu ha
  obtain ⟨hc,hj,h₃⟩ := b.few_weighted hs hf hu ha hm he
  exact few_false hs hf h hc hj h₃ (fun _ => b.few_low hs hf hu ha hm)
    (fun hy => b.few_high hs hf hu H he ha hm (small_negative hs hf h hc).le hy (h₃ true))

end FixT.Chain
