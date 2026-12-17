module

public import LargeKT.BridgeInput
public import LargeKT.Dichotomy

/-! Control of the finite scalar price estimate by the size of the two windows. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

theorem Prices.Covers.mono {b : CriticalExample} {p : Prices b} {h h' e e' : ℝ}
    (hc : p.Covers h e) (hh : h ≤ h') (he : e ≤ e') : p.Covers h' e' := by
  constructor
  · apply hc.total.trans
    apply add_le_add he
    apply av_mono
    intro E _
    unfold success
    split
    · rename_i hσ
      exact normalCDF_strictMono.monotone
        (div_le_div_of_nonneg_right (add_le_add le_rfl hh) hσ.le)
    · split_ifs <;> linarith
  · intro a ha
    exact (hc.low a (by linarith)).trans (add_le_add he le_rfl)

namespace CutGrid

variable {b : CriticalExample} {L ε H : ℝ} {R : ℕ} (g : CutGrid b.coreSize)

def budget (t R : ℕ) (ε L H : ℝ) :=
  ε + (1 + 1 / ε) * (g.step / (t : ℝ)) + 200 * L / Real.sqrt H +
    2 * (Fintype.card g.Cuts + 1 : ℝ) * (R * (1 + 1 / ε) + 2 * |normalQuantile ε|) / t + 2 / t

theorem active_bound (u : g.Cuts → ℝ) (S : ℝ) :
    #(activeLabels b.coreSize (fun i => priceDeviation g.cut u g.a i / S)) ≤ 2 * g.a := by
  let B := range g.a ∪ Ico (g.a + g.middle) b.coreSize
  have hs : activeLabels b.coreSize (fun i => priceDeviation g.cut u g.a i / S) ⊆ B := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    by_cases h : i < g.a
    · exact mem_union_left _ (mem_range.mpr h)
    refine mem_union_right _ (mem_Ico.mpr ⟨?_, hi⟩)
    by_contra! h'
    have hid : prefixPrice g.cut u i = prefixPrice g.cut u g.a := by
      unfold prefixPrice
      apply sum_congr rfl
      intro q _
      rcases g.separated q with hq | hq
      · simp only [ite_eq_right (not_lt.mpr (hq.trans (not_lt.mp h))), ite_eq_right (not_lt.mpr hq)]
      · simp only [ite_eq_left (h'.trans_le hq), ite_eq_left ((not_lt.mp h).trans_lt
          (h'.trans_le hq))]
    exact he (by simp [priceDeviation, hid])
  apply (card_le_card hs).trans (le_trans (card_union_le ..) _)
  rw [card_range, Nat.card_Ico]
  have := g.end_eq
  omega

theorem make_prices (hb : Residual b) (heb : GaussianSumInequality) (hL : 0 ≤ L)
    (hR : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1/100) (hH : 1 ≤ H)
    (hscale : H * b.t ≤ (g.a : ℝ)) (hfirst : ε * b.t ≤ (g.w : ℝ))
    (hl : g.omitted R ε ≤ 1/2) (B : BridgeData g.a g.middle b.k R L ε) :
    ∃ p : Prices b, #(activeLabels b.coreSize p.w) ≤ 2 * g.a ∧
      p.Covers (g.budget b.t R ε L H + ε) (g.omitted R ε + 2*ε) := by
  have ht := b.ht
  have ht' : 0 < b.t := by omega
  let _ : Nonempty (g.types R ε) := g.types_nonempty hb.toRegular hR hε hl
  let c := g.system hb.toRegular hL hR hε hε' B
  obtain ⟨p, u, σ, S, hu, hσ, hS, hpσ, hpr, hpw, hc⟩ :=
    c.price_envelope hb.toOrdinary (g.bands hb.toRegular hL hR hε hε' B) (heb _ _)
  have hn : NormalizedEnergy b.coreSize b.t (fun i => priceDeviation g.cut u g.a i / S)
      (σ/S) (prefixPrice g.cut u g.a / S) := by
    have he := p.normalized
    rw [hpσ, hpr, hpw] at he
    exact he
  have heq := g.end_eq
  have hw := g.head
  have hhead := (normalized_head_price ht' hS hu hn hε (by linarith)
    hfirst (by omega) (fun q => (g.bounds q).1)).1
  have hleft := normalized_cut_price ht' hS hu hn hH (g.bounds g.left).2
    (.inl (by rw [g.cut_left]; exact ⟨le_rfl, hscale⟩))
  have hright := normalized_cut_price ht' hS hu hn hH (g.bounds g.right).2
    (.inr (by rw [g.cut_right, show b.coreSize - (g.a + g.middle) = g.a by omega]
              exact ⟨Nat.lt_add_of_pos_right g.central_length, hscale⟩))
  have hcost : c.cost u σ S ≤ g.budget b.t R ε L H :=
    normalized_cost_bound hS hn hε.le (Nat.cast_nonneg R)
      (by positivity : 0 ≤ 2 * |normalQuantile ε|)
      (by positivity : 0 ≤ (g.step : ℝ) / b.t) hL hhead _ _ hleft hright (g.loss_total b.t L u).le
  refine ⟨p, ?_, hc.mono ?_ le_rfl⟩
  · rw [hpw]
    exact g.active_bound u S
  · exact add_le_add hcost (mul_le_of_le_one_left hε.le p.normalized.gaussian_le)

end CutGrid

end

end LargeKT
