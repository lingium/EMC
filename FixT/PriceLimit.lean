module

public import FixT.Bulk

/-! Uniform passage from pointwise bounds to the limiting total. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology
namespace FixT
noncomputable section

def AtMost (f : ℕ → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in along, f n ≤ a+ε

theorem atMost_of_limit {f g : ℕ → ℝ} {a b : ℝ} (h : Converges g b)
    (hle : b ≤ a) (hf : ∀ᶠ n in along, f n ≤ g n) : AtMost f a := by
  intro ε hε
  exact (hf.and (h.eventually_lt_const (show b < a+ε by linarith))).mono
    fun _ hn => hn.1.trans hn.2.le

theorem atMost_zero {f : ℕ → ℝ} (h : ∀ n, f n = 0) : AtMost f 0 := by
  intro ε hε
  exact Eventually.of_forall fun n => by rw [h]; linarith

theorem all_of_select {V : ℕ → Edge} {P : ℕ → ℕ → Prop}
    (h : ∀ i : ℕ → ℕ, (∀ᶠ n in along, i n ∈ V n ∧ ¬P n (i n)) → False) :
    ∀ᶠ n in along, ∀ i ∈ V n, P n i := by
  classical
  by_contra H
  have hh : ∀ᶠ n in along, ∃ i ∈ V n, ¬ P n i := by
    have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp H)
    exact hh.mono fun n hn => by push Not at hn;exact hn
  let Q := fun n i => i ∈ V n ∧ ¬P n i
  let i := fun n => if hh : ∃ j, Q n j then hh.choose else 0
  apply h i
  exact hh.mono fun n hn => by unfold i;rw [dite_eq_left hn];exact hn.choose_spec

namespace Quartic.Params
variable {s : ℕ} {b : Chain s} (P : Params)

def LocalLimit (b : Chain s) (r d pp pn U L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in along, P.Local s (b.V n) (b.T n) r d (pp+ε) (pn+ε) U L

theorem total_limit (hs : 3 ≤ s) (hu : Upper s) (hv : P.Valid) (hg : P.g = p s)
    (hc : P.C = odds s) {r d pp pn U L κ R D : ℝ}
    (hl : P.LocalLimit b r d pp pn U L)
    (hk : Converges (fun n => L*(U*((b.T n).linearEnergy s (b.V n) - b.negAt n) -
      Trunc.third (p s) (b.V n) (b.rawSlope n))) κ)
    (hR : AtMost (fun n => P.shift s (b.V n) (b.T n) r d) R)
    (hD : AtMost (fun n => bern (p (s+1)) (b.V n) (P.extra (b.T n) s (b.V n))) D) :
    κ ≤ P.atLimit b r+pp*(b.v-b.negEnergy)+pn*b.negEnergy+R+D := by
  have hlim (ε : ℝ) (hε : 0 < ε) :
      κ ≤ P.atLimit b r+(pp+ε)*(b.v-b.negEnergy)+(pn+ε)*b.negEnergy+(R+ε)+(D+ε) := by
    have hv' := b.v_limit hs
    have hn := b.neg_limit hs
    have ht := ((((P.core_limit hs b r).add ((hv'.sub hn).const_mul (pp+ε))).add
      (hn.const_mul (pn+ε))).add_const (R+ε)).add_const (D+ε)
    apply le_of_tendsto_of_tendsto hk ht
    filter_upwards [hl ε hε,hR ε hε,hD ε hε] with n hn hr hd
    have h := P.finite_price hs hu (b.standard n) hv hg hc hn
    dsimp only at h
    change _ ≤ P.atTable s (b.V n) (b.T n) r +
      (pp+ε)*((b.T n).linearEnergy s (b.V n)-(b.T n).negVar s (b.V n)) +
      (pn+ε)*(b.T n).negVar s (b.V n)+(R+ε)+(D+ε)
    change L*(U*((b.T n).linearEnergy s (b.V n)-(b.T n).negVar s (b.V n)) -
      Trunc.third (p s) (b.V n) ((b.T n).w s (b.V n))) ≤ _
    linarith only [h,hr,hd]
  have hh := ((((accuracy.const_add pp).mul_const (b.v-b.negEnergy)).const_add (P.atLimit b r)).add
    ((accuracy.const_add pn).mul_const b.negEnergy)).add (accuracy.const_add R)
  have h' := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := κ)) (hh.add (accuracy.const_add D))
    (Eventually.of_forall fun n => hlim (1/((n:ℝ)+1)) (by positivity))
  simpa using h'

theorem plain_limit (hs : 3 ≤ s) (hu : Upper s) (hv : P.Valid) (hg : P.g = p s)
    (hc : P.C = odds s) {r d pp pn R D : ℝ}
    (hl : P.LocalLimit b r d pp pn 0 0)
    (hR : AtMost (fun n => P.shift s (b.V n) (b.T n) r d) R)
    (hD : AtMost (fun n => bern (p (s+1)) (b.V n) (P.extra (b.T n) s (b.V n))) D) :
    0 ≤ P.atLimit b r+pp*(b.v-b.negEnergy)+pn*b.negEnergy+R+D :=
  P.total_limit hs hu hv hg hc hl (by simp [Converges]) hR hD

end Quartic.Params
end
end FixT
