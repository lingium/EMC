module

public import FixT.PriceLimit

/-! Compactness for a sequence of individual coordinates. No cardinality
bound on the ground enters the worsening of a pointwise estimate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology
namespace FixT
noncomputable section
variable {s : ℕ} {b : Chain s} {i : ℕ → ℕ}

structure Falling (b : Chain s) (i : ℕ → ℕ) where
  β : ℝ
  η : ℝ
  βpos : 0 ≤ β
  ηpos : 0 ≤ η
  βlim : Converges (fun n => (b.T n).beta (s+1) (b.V n) (i n)) β
  ηlim : Converges (fun n => (b.T n).eta (s+1) (b.V n) (i n)) η
  neg : ∀ᶠ n in along, i n ∈ b.V n ∧ (b.T n).w s (b.V n) (i n) < 0

theorem falling_exists (hs : 3 ≤ s) (hn : ∀ᶠ n in along,
    i n ∈ b.V n ∧ (b.T n).w s (b.V n) (i n) < 0) : Nonempty (Falling b i) := by
  obtain ⟨β,hb,hl⟩ := unit_limit (f := fun n => (b.T n).beta (s+1) (b.V n) (i n))
    (fun n => ((b.T n).section_probs hs _ _).1)
  obtain ⟨η,he,hr⟩ := unit_limit (f := fun n => (b.T n).eta (s+1) (b.V n) (i n))
    (fun n => ((b.T n).section_probs hs _ _).2)
  exact ⟨⟨β,η,hb.1,he.1,hl,hr,hn⟩⟩

namespace Falling
variable (k : Falling b i)

def size := k.β + odds s*k.η
theorem size_nonneg (hs : 3 ≤ s) : 0 ≤ k.size :=
  add_nonneg k.βpos (mul_nonneg (odds_pos hs).le k.ηpos)

theorem size_limit :
    Converges (fun n => (b.T n).downSize s (b.V n) (i n)) k.size :=
  k.βlim.add (k.ηlim.const_mul _)

include k in
theorem down (hs : 3 ≤ s) (hu : Upper s) :
    ∀ᶠ n in along, i n ∈ b.V n ∧ (b.T n).Down (b.V n) (i n) ∧
      0 < (b.T n).downSize s (b.V n) (i n) := by
  filter_upwards [k.neg] with n hn
  have hd := ((b.standard n).unate _ hn.1).resolve_left fun h =>
    hn.2.not_ge (h.signed hs hu (b.standard n) hn.1).1
  refine ⟨hn.1,hd,?_⟩
  have hh := hn.2
  rwa [hd.w_eq hs,neg_lt_zero] at hh

theorem constraints (hs : 3 ≤ s) (hu : Upper s) :
    k.size ≤ b.m ∧ k.η+p s*k.β ≤ b.a ∧ odds (s+1)*p s*k.η ≤ k.β ∧
    (1+odds s*p s^2)*k.η ≤ b.a ∧ (1+p s)*odds s*k.η ≤ k.size := by
  have hd := k.down hs hu
  have h₁ := le_of_tendsto_of_tendsto (k.ηlim.add (k.βlim.const_mul (p s))) b.middle_limit
    (hd.mono fun n hn => Table.cost_middle hs hn.1 (b.standard n).extend)
  have h₂ := le_of_tendsto_of_tendsto ((k.ηlim.const_mul (odds (s+1)*p s)).sub k.βlim)
      b.vanishes (hd.mono fun n hn => b.delete n _ hn.1 hn.2.1)
  have h₃ : odds s*p s*k.η ≤ k.β := by
    linarith only [h₂,mul_le_mul_of_nonneg_right (odds_strict hs).le (mul_nonneg (probs hs).1.le k.ηpos)]
  refine ⟨le_of_tendsto_of_tendsto k.size_limit (b.peak_limit hs).1
    (hd.mono fun _ h => Table.peak_max h.1 h.2.1 s),h₁,sub_nonpos.mp h₂,?_,?_⟩
  · linarith only [h₁,mul_le_mul_of_nonneg_left h₃ (probs hs).1.le]
  · unfold size; linarith only [h₃]

include k in
theorem gain_control (hs : 3 ≤ s) (hu : Upper s) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ∀ᶠ n in along,
      -(1-p s^2)*(chiMax s+(1-p s^2)*odds s*(b.T n).eta (s+1) (b.V n) (i n)) ≤
      (b.T n).gamma s (b.V n) θ (i n) := by
  filter_upwards [k.down hs hu] with n hn
  obtain ⟨hi,hd,hpos⟩ := hn
  apply le_trans _ (hd.gamma hs hu (b.standard n) hi hθ hθ' hpos)
  let T := b.T n
  let V := b.V n
  let r := T.proportion s V (i n)
  let m := T.downSize s V (i n)
  obtain ⟨hr,hr'⟩ : r ∈ Set.Icc (0:ℝ) 1 := T.fractions hs V _
  have hD := (conditional_bias hs).2.2.2
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (sub_nonneg.mpr (pow_le_one₀ hD.1.le hD.2)))
  have hrm : (1-r)*m = odds s*T.eta (s+1) V (i n) := by
    rw [sub_mul,one_mul,show r*m = T.beta (s+1) V (i n) from div_mul_cancel₀ _ hpos.ne']
    unfold m Table.downSize; ring
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (p (s+1)*p s*odds s) (p s/4))
    (sub_nonneg.mpr hr')
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (p (s+1)*p s*odds s) (p s/4)) hr
  have h₃ : 0 ≤ p s*(1+p s)*r^2*m := by
    have hp := hD.1
    have : 0 < m := hpos
    positivity
  change Light.gain s m r ≤ chiMax s+(1-p s^2)*odds s*T.eta (s+1) V (i n)
  dsimp only [Light.gain,Light.input,Light.Data.Q,Light.Data.d,chiMax]
  linarith only [h₁,h₂,h₃,congrArg (fun x => (1-p s^2)*x) hrm]
end Falling
end
end FixT
