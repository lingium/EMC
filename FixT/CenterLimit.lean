module

public import FixT.PinSlope

/-! Uniform head gap for any choice of s increasing points, including
auxiliary points used only when the original ground is too small. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {s : ℕ} {V H : Edge} {T : Table}

theorem head_level (hs : 3 ≤ s) (hv : H ⊆ V) (hh : #H = s) (T : Table) :
    x (s+1)*(prob (s+1) V T.B-x (s+1)) ≤ baseMass s *
      bern (p (s+1)) (V \ H) (T.F (s+1)) := by
  have ht : 3 ≤ s+1 := by omega
  have hp := (probs ht).1
  have hq : p (s+1) ≤ 1 := by linarith [(probs ht).2.1,(probs ht).2.2]
  have hx : 0 < x (s+1) := by linarith [(phase_bounds ht).1]
  have hb := (LogComparison.group_pos hs).2
  have hh₁ := F_restrict hs hv hh (fun A => flag (T.B A)) (fun _ => flag_le_one _)
  have hh₂ : x (s+1)*prob (s+1) (V \ H) T.B ≤ bern (p (s+1)) (V \ H) (T.F (s+1)) := by
    rw [prob,← bern_mul]
    apply bern_le hp.le hq
    intro A _
    rw [T.F_formula ht]
    exact le_add_of_nonneg_right (mul_nonneg (by simpa [baseMass,x] using hb.le) (flag_nonneg _))
  unfold prob at *
  linarith only [mul_le_mul_of_nonneg_left hh₁ hx.le,mul_le_mul_of_nonneg_left hh₂ hb.le]

namespace Chain
variable {b : Chain s} {H : ℕ → Edge}

structure Initial (b : Chain s) (H : ℕ → Edge) : Prop where
  sub : ∀ᶠ n in along, H n ⊆ b.V n
  size : ∀ᶠ n in along, #(H n) = s
  inc : ∀ᶠ n in along, ∀ j ∈ H n, (b.T n).Up (b.V n) j

def headMass (b : Chain s) (H : ℕ → Edge) (n : ℕ) :=
  bern (p (s+1)) (b.V n \ H n) ((b.T n).F (s+1))

theorem Initial.limit (h : b.Initial H) (hs : 3 ≤ s) (ha : 0 < b.a) :
    ∃ α : ℝ, Converges (b.headMass H) α ∧ 4*p (s+1)/7 ≤ α := by
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨hz,hq,hzq⟩ := probs ht
  have hp : p (s+1) ≤ 1 := by linarith
  have hb := (LogComparison.group_pos hs).2
  have hx : 0 < x (s+1) := by linarith [(phase_bounds ht).1]
  let k := fun n => bern (p (s+1)) (b.V n \ H n) ((b.T n).headMiss s (H n))
  have hbound (V : Edge) (f : Edge → ℝ) (hf : ∀ A ⊆ V, 0 ≤ f A ∧ f A ≤ 1) :
      bern (p (s+1)) V f ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(bern_const ..).ge.trans (bern_le hz.le hp fun _ ha => (hf _ ha).1),
     (bern_le hz.le hp fun _ ha => (hf _ ha).2).trans_eq (bern_one ..)⟩
  obtain ⟨α,_,hα⟩ := bounded_limit (f := b.headMass H)
    (Eventually.of_forall fun n => hbound _ _ fun A _ => (b.T n).F_bounds ht A)
  obtain ⟨β,_,hβ⟩ := bounded_limit (f := k) (a := 0) (b := 1) (by
    filter_upwards [h.size,h.inc] with n hh hi
    apply hbound
    intro A hA
    obtain ⟨hl,hr⟩ := Table.head_sum hs hh hi hA
    exact ⟨hl,by linarith [((b.T n).F_bounds ht A).1]⟩)
  have h₁ := le_of_tendsto_of_tendsto b.value
    (((hα.sub hβ).const_mul (baseMass s)).const_add (x (s+1)))
    ((h.sub.and h.size).mono fun n hn => Table.head_budget hs hn.1 hn.2 (b.T n))
  have h₂ : β ≤ α := by
    apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [h₁]
  have h₃ := le_of_tendsto_of_tendsto
    (((b.middle.add b.levels.1).sub_const (x (s+1))).const_mul (x (s+1)))
    (hα.const_mul (baseMass s)) (by
      filter_upwards [h.sub,h.size] with n hl hh
      rw [sub_add_cancel]
      exact head_level hs hl hh (b.T n))
  have hpos : 0 < α := by
    apply pos_of_mul_pos_right (a := baseMass s) _ hb.le
    have hy : 0 < 1-x (s+1) := by simpa [baseMass,x] using hb
    unfold ell at h₃
    linarith only [h₃,mul_pos (mul_pos hx ha) hy]
  refine ⟨α,hα,head_gap_scalar hs hpos h₂ ?_⟩
  apply le_of_tendsto_of_tendsto ((hα.const_mul (p s)).div_const (1+3*p s/2))
    ((hα.mul hβ).add (((hα.add hβ).mul ((hα.const_sub 1).sub hβ)).const_mul (p s/6)))
  filter_upwards [h.sub,h.size,h.inc] with n hl hh hi
  exact head_criterion_of_inc hs (b.standard n) hl hh hi

end Chain
end
end FixT
