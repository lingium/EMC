module

public import FixT.Critical
public import LargeKT.SmallClique

/-! A variable margin for the clique side. The defect is measured on the entire slice. -/

@[expose] public section

open Filter Topology Finset LargeKT

namespace FixT
noncomputable section

variable {k t n d : ℕ} {F : Family}

def missed (n k t : ℕ) (F : Family) : ℝ :=
  (#(LargeKT.slice (k*t-1) k \ F) : ℝ) / n.choose k

def outside (n k t : ℕ) (F : Family) : ℝ :=
  (#((range n \ range (t-1)).powersetCard k ∩ F) : ℝ) / n.choose k

theorem small_clique (hk : 2 ≤ k) (ht : 3 ≤ t) (hn : k*t ≤ n)
    (hf : F ⊆ LargeKT.slice n k) (hs : Shifted F) (hfree : ¬ HasMatching F t)
    (hsmall : 2 * ((t-1 : ℕ) : ℝ) * missed n k t F ≤
      2 * ((clique k t : ℝ) / n.choose k) - 1) : #F ≤ clique k t := by
  let N := k*t-1
  let s : ℝ := ↑(t-1 : ℕ)
  have hr := rank_bounds hk (show 2 ≤ t by omega)
  have hN : k ≤ N := by unfold N; omega
  have hlo : N ≤ n := (Nat.sub_le ..).trans hn
  have ha : (0 : ℝ) < N.choose k := Nat.cast_pos.mpr (Nat.choose_pos hN)
  have hb : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos (hN.trans hlo))
  have hab : (N.choose k : ℝ) ≤ n.choose k := Nat.cast_le.mpr (Nat.choose_le_choose _ hlo)
  have hm : 2 * s * defect F N k * (N.choose k : ℝ) ≤ 2 * N.choose k - n.choose k := by
    unfold missed clique at hsmall
    rw [← mul_div_assoc, ← mul_div_assoc, div_sub_one hb.ne', div_le_div_iff_of_pos_right hb] at hsmall
    rw [mul_assoc, defect, div_mul_cancel₀ _ ha.ne']
    exact hsmall
  have hv : s * defect F N k ≤ 1 := by
    apply (mul_le_mul_iff_left₀ ha).mp
    linarith only [hm, hb]
  by_contra! hex
  have hroot := clique_root_density hf hs (by omega) hN hlo hex
  have hvar := clique_link_variance hk (by omega) rfl hfree hv
  have hlink : 0 ≤ linkDensity F N k := by unfold linkDensity; positivity
  have haux : (n.choose k : ℝ) - N.choose k ≤ (1-s*defect F N k)^2 * N.choose k := by
    linarith only [hm, mul_nonneg (sq_nonneg (s * defect F N k)) ha.le]
  apply hroot.not_ge
  refine (mul_le_mul_of_nonneg_left haux hlink).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ha.le
  exact hvar.trans (by nlinarith [sq_nonneg (defect F N k)])

/-- A tolerance independent of k is enough on the clique side. -/
theorem clique_tolerance (ht : 3 ≤ t) (hd : 1 ≤ d) (h : x t < q t ^ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ F : Family, F ⊆ LargeKT.slice (ground t d k) k →
      Shifted F → ¬ HasMatching F t → missed (ground t d k) k t F ≤ ε → #F ≤ clique k t := by
  let s : ℝ := ↑(t-1 : ℕ)
  have hs : 0 < s := Nat.cast_pos.mpr (by omega)
  have hx := (phase_bounds ht).1
  refine ⟨(x t - 1/2)/s, div_pos (by linarith) hs, ?_⟩
  filter_upwards [eventually_ge_atTop 2, (clique_limit ht hd).eventually_const_lt h]
    with k hk hk' F hf hsh hfree hm
  apply small_clique hk ht (ground_ge ht hd k) hf hsh hfree
  rw [le_div_iff₀ hs] at hm
  change 2 * s * _ ≤ _
  linarith

end
end FixT
