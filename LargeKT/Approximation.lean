module

public import LargeKT.GridScale
public import LargeKT.CanonicalContact
public import LargeKT.ScalarLimit

/-! From a local central bridge to an asymptotic price approximation. -/

@[expose] public section

open Finset Filter Topology

namespace LargeKT

noncomputable section

def Accurate (b : CriticalExample) (j : ℕ) (p : Prices b) : Prop :=
  let L := (#(activeLabels b.coreSize p.w) : ℝ) / b.t
  L^2 / b.k ≤ 1 / (j : ℝ) ∧ L / b.t ≤ 1 / (j : ℝ) ∧ p.Covers (10/j) (10/j)

theorem eventually_accurate (hbridge : LocalBridge) (heb : GaussianSumInequality)
    {b : ℕ → CriticalExample} (hb : ResidualSequence b) {j : ℕ} (hj : 100 ≤ j) :
    ∀ᶠ l in atTop, ∃ p : Prices (b l), Accurate (b l) j p := by
  have hjp : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hε : (0 : ℝ) < 1 / j := by positivity
  have hε' : (1 : ℝ) / j ≤ 1/100 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hj)
  obtain ⟨L, hL, hbr⟩ := hbridge _ hε hε'
  obtain ⟨H, hh⟩ := exists_nat_gt ((200 * L * j)^2)
  have hH : 1 ≤ H := Nat.cast_pos.mp ((sq_nonneg _).trans_lt hh)
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hcut : 200 * L / Real.sqrt H ≤ 1 / (j : ℝ) := by
    have hp := Real.sqrt_pos_of_pos (by linarith : (0 : ℝ) < H)
    rw [div_le_div_iff₀ hp hjp, one_mul]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hh.le
  let R := (2*H+2)*j
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨K, hK⟩ := hbr R
  have ht : Tendsto (fun l => ((b l).t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hb.escapes.2
  filter_upwards [hb.escapes.1.eventually (eventually_ge_atTop K),
    hb.escapes.1.eventually (eventually_ge_atTop (4*H+2)),
    hb.escapes.1.eventually (eventually_ge_atTop ((2*H)^2 * j)),
    hb.escapes.2.eventually (eventually_ge_atTop (j^3)),
    hb.escapes.2.eventually (eventually_ge_atTop (2*H*j)),
    ht.eventually (eventually_ge_atTop (CutGrid.roundingCost H j * j))]
    with l hkK hk hkH htj htH hcost
  have h := (hb l).2.2
  have h10 : 10 ≤ (b l).t := le_trans (by norm_num) h.large
  have ht' : j ≤ (b l).t := (Nat.le_self_pow (by decide : 3 ≠ 0) j).trans htj
  let g := CutGrid.atScale hH hj hk h10
  have hroom : 4*(b l).k ≤ g.middle := CutGrid.scale_room hH hj hk h10
  obtain ⟨B⟩ := hK g.a g.middle (b l).k hkK hroom
  have ho : g.omitted R (1/j) ≤ 6 / (j : ℝ) := CutGrid.scale_discard hH hj hk h10 ht' h.toRegular
  have ho' : g.omitted R (1/j) ≤ 1/2 := ho.trans (by
    rw [div_le_iff₀ hjp]
    have : (100:ℝ) ≤ j := by exact_mod_cast hj
    linarith)
  have hfirst : (1 / (j : ℝ)) * (b l).t ≤ g.w := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hjp]
    have he := Nat.lt_mul_div_succ (b l).t (by omega : 0 < j)
    rw [Nat.mul_comm] at he
    exact_mod_cast he.le
  have hwidth : (H : ℝ) * (b l).t ≤ g.a := by
    change (H : ℝ) * (b l).t ≤ ↑(H * (b l).t : ℕ)
    simp
  obtain ⟨p, hp, hc⟩ := g.make_prices h heb hL hR hε hε' hH' hwidth hfirst ho' B
  obtain ⟨h1, h2⟩ := CutGrid.scale_support hH hj hk h10 hkH htH p hp
  refine ⟨p, h1, h2, hc.mono (CutGrid.scale_cost hH hj hk h10 htj hcut hcost) ?_⟩
  apply (add_le_add ho le_rfl).trans
  rw [show (6:ℝ)/j = 6*(1/j) by ring, show (10:ℝ)/j = 10*(1/j) by ring]
  linarith

/-- Diagonalize over the precision. This does not require an explicit rate of
convergence in the local bridge estimate. -/
theorem price_approximation (hbridge : LocalBridge) (heb : GaussianSumInequality) :
    PriceApproximation := by
  classical
  intro b hb
  let good (l j : ℕ) := ∃ p : Prices (b l), Accurate (b l) j p
  let J (l : ℕ) := Nat.findGreatest (good l) l
  have hj : Tendsto J atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (max 100 j),
      eventually_accurate hbridge heb hb (le_max_left 100 j)] with l hl hgood
    exact (le_max_right ..).trans (Nat.le_findGreatest hl hgood)
  have hgood : ∀ᶠ l in atTop, good l (J l) := by
    filter_upwards [eventually_ge_atTop 100,
      eventually_accurate hbridge heb hb (le_refl 100)] with l hl hgood
    exact Nat.findGreatest_spec hl hgood
  have hp : ∀ l, ∃ p : Prices (b l), good l (J l) → Accurate (b l) (J l) p := by
    intro l
    by_cases h : good l (J l)
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · have hnorm : NormalizedEnergy (b l).coreSize (b l).t (fun _ => 0) 0 1 := by
        constructor <;> simp [canonicalEnergy]
      exact ⟨⟨_, _, _, antitone_const, hnorm⟩, fun h' => (h h').elim⟩
  choose p hacc using hp
  have hJ := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hj
  have h10 : Tendsto (fun l => (10 : ℝ) / J l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hJ
  have h1 : Tendsto (fun l => (1 : ℝ) / J l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hJ
  refine ⟨p, _, _, ⟨?_, ?_⟩, h10, h10, hgood.mono (fun l hl => (hacc l hl).2.2)⟩
  · exact squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (hgood.mono fun l hl => (hacc l hl).1) h1
  · exact squeeze_zero' (Eventually.of_forall fun _ => div_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (hgood.mono fun l hl => (hacc l hl).2.1) h1

/-- Conditional reduction to the four analytic inputs. -/
theorem existence_of_analytic_inputs
    (hbridge : LocalBridge) (heb : GaussianSumInequality)
    (hzero : Canonical.ZeroEquality) (hc : Canonical.ContactWindowEstimates) :
    LargeParameterEMC :=
  existence_of_price_and_scalar_results (price_approximation hbridge heb)
    (Canonical.scalar_stability_of_window_estimates hzero hc scalar_characteristic_approximation)

end

end LargeKT
