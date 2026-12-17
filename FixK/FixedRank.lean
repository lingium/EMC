module

public import FixK.Dichotomy
public import FixK.Crossing
public import FixK.Star

/-! The ordinary Erdős matching bound at fixed uniformity. -/

@[expose] public section

open Finset LargeKT

namespace FixK

/-- For each rank the threshold is independent of the size of the ground set. -/
theorem fixed_rank (k : ℕ) (hk : 2 ≤ k) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t n : ℕ, T ≤ t → k * t ≤ n → LargeKT.EMC n k t := by
  obtain ⟨P, T₀, hp, hbounds⟩ := crossing_bounds k hk
  obtain ⟨d, hd, T₁, hc⟩ := no_near_clique k hk
  let e := Star.distance k P
  have he : 0 < e := Star.distance_pos k P
  obtain ⟨T₂,hT,ha⟩ := dichotomy hk (half_pos (lt_min hd he))
  let T₃ := Star.scale k P + Star.denom k
  refine ⟨T₀+T₁+T₂+T₃, by omega, ?_⟩
  intro t n ht hn
  apply Holds.ordinary
  apply (all_sizes_iff hk (by omega : 2 ≤ t)).mpr _ n hn
  refine ⟨fun b => ?_⟩
  let s : System := ⟨k,t,b⟩
  obtain ⟨hr,hs⟩ := hbounds s rfl (by change T₀ ≤ t; omega)
  have h₁ := hc s rfl (by change T₁ ≤ t; omega) hr
  have h₂ : e ≤ s.outsideStar := Star.no_close s hp (by change T₃ ≤ t; omega) hs
  have h₃ := ha s rfl (by change T₂ ≤ t; omega)
  exact (half_lt_self (lt_min hd he)).not_ge ((min_le_min h₁ h₂).trans h₃)

end FixK
