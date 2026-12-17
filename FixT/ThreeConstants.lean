module

public import FixT.ThreeStates

/-!
# Constant support and finite stability for three colours

Elimination of the 022 mass gives a homogeneous polynomial identity for
arbitrary real weights. On probability vectors its positive terms also
bound the nonconstant energy and the distance to the two possible laws.
-/

@[expose] public section

namespace FixT.Three

open State
noncomputable section

def score (π : Masses) : ℝ := meanK π + 5/9*(meanB π - meanK π)
def sigma (π : Masses) : ℝ := 5*meanB π + 4*meanK π - 5*total π
def constantTerm (π : Masses) : ℝ := constant (meanB π) (meanK π) (meanQ π) (meanP π)

/-- The four types absent in both extremal laws. -/
def off (π : Masses) : ℝ := π s000 + π s001 + π s011 + π s012

def linear (a b c d e f : ℝ) : ℝ :=
  4284*a + 3846*b + 2214*c + 2967*d + 1119*e + 1161*f

def triangle (a b c d e f : ℝ) : ℝ :=
  720*a^2 + 4884*a*b + 3161*b^2 + 324*a*c + 2061*b*c +
    5556*a*d + 5669*b*d + 2502*c*d + 2258*d^2 +
    294*a*e + 994*b*e + 36*c*e + 1115*d*e + 2*e^2 +
    540*a*f + 819*b*f + 189*c*f + 801*d*f + 9*e*f

def linearTerm (π : Masses) : ℝ :=
  linear (π s000) (π s001) (π s002) (π s011) (π s012) (π s111)

def triangularTerm (π : Masses) : ℝ :=
  triangle (π s000) (π s001) (π s002) (π s011) (π s012) (π s111)

theorem eliminate (π : Masses) :
    π s022 = sigma π + 5*π s000 + 10/3*π s001 + 2*π s002 + 5/3*π s011 + π s012/3 := by
  unfold sigma meanB meanK total
  ring

theorem elimination_identity (π : Masses) :
    81*(constantTerm π - meanR π*total π) =
      triangularTerm π + sigma π*linearTerm π + 828*(sigma π)^2 := by
  unfold constantTerm constant integrand termA termB termC termD sigma meanB meanK meanQ
    meanP meanR total triangularTerm triangle linearTerm linear
  ring

private theorem triangle_lower {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    (a+b+d+e)^2 + 189*c*f ≤ triangle a b c d e f := by
  have h : triangle a b c d e f - ((a+b+d+e)^2 + 189*c*f) =
      719*a^2 + 4882*a*b + 3160*b^2 + 324*a*c + 2061*b*c +
      5554*a*d + 5667*b*d + 2502*c*d + 2257*d^2 +
      292*a*e + 992*b*e + 36*c*e + 1113*d*e + e^2 +
      540*a*f + 819*b*f + 801*d*f + 9*e*f := by unfold triangle; ring
  rw [← sub_nonneg, h]
  positivity

variable {π : Masses} {E : ℝ}

theorem Probability.scaled (h : Probability π) : sigma π = 9*(score π - 5/9) := by
  rw [sigma, h.norm, score]
  ring

theorem Probability.triangle (h : Probability π) :
    (off π)^2 + 189 * π s002 * π s111 ≤ triangularTerm π :=
  triangle_lower (h.nn _) (h.nn _) (h.nn _) (h.nn _) (h.nn _) (h.nn _)

theorem Probability.linear_bounds (h : Probability π) : 0 ≤ linearTerm π ∧ linearTerm π ≤ 4284 := by
  unfold linearTerm linear
  have hn := h.norm
  unfold total at hn
  constructor <;> linarith only [hn, h.nn s000, h.nn s001, h.nn s002, h.nn s011,
    h.nn s012, h.nn s022, h.nn s111]

/-- The upper estimate for the sum of the constant term and the nonconstant
support contributions. -/
structure Estimate (π : Masses) (E : ℝ) : Prop extends Probability π where
  nonneg : 0 ≤ E
  upper : constantTerm π + E ≤ meanR π

theorem Estimate.inequality (h : Estimate π E) :
    (off π)^2 + 189 * π s002 * π s111 + 81*E + 828*(sigma π)^2 ≤
      -(sigma π)*linearTerm π := by
  have he := elimination_identity π
  rw [h.norm, mul_one] at he
  linarith only [he, h.upper, h.toProbability.triangle]

theorem Estimate.sigma_nonpos (h : Estimate π E) : sigma π ≤ 0 := by
  by_contra! hs
  have hn := mul_nonneg (h.nn s002) (h.nn s111)
  linarith only [h.inequality, h.nonneg, sq_nonneg (off π), hn, sq_pos_of_pos hs,
    mul_nonneg hs.le h.toProbability.linear_bounds.1]

theorem Estimate.score_le (h : Estimate π E) : score π ≤ 5/9 := by
  linarith only [h.toProbability.scaled, h.sigma_nonpos]

/-- A dimension-free error estimate retaining the positive mixed term. -/
theorem Estimate.deficit (h : Estimate π E) :
    (off π)^2 + 189 * π s002 * π s111 + 81*E + 828*(sigma π)^2 ≤
      4284 * (-sigma π) :=
  h.inequality.trans ((mul_le_mul_of_nonneg_left h.toProbability.linear_bounds.2
    (neg_nonneg.mpr h.sigma_nonpos)).trans_eq (mul_comm ..))

theorem Estimate.energy (h : Estimate π E) : E ≤ 476 * (5/9 - score π) := by
  linarith only [h.deficit, h.toProbability.scaled, sq_nonneg (off π), sq_nonneg (sigma π),
    mul_nonneg (h.nn s002) (h.nn s111)]

theorem Estimate.equality (h : Estimate π E) (hs : score π = 5/9) :
    E = 0 ∧ π s000 = 0 ∧ π s001 = 0 ∧ π s011 = 0 ∧ π s012 = 0 ∧
      ((π s111 = 1 ∧ π s002 = 0 ∧ π s022 = 0) ∨
       (π s111 = 0 ∧ π s002 = 1/3 ∧ π s022 = 2/3)) := by
  have hz : sigma π = 0 := by rw [h.toProbability.scaled, hs]; ring
  have hd := h.deficit
  rw [hz] at hd
  have ht := mul_nonneg (h.nn s002) (h.nn s111)
  have ho : off π = 0 := sq_eq_zero_iff.mp
    (by linarith only [hd, h.nonneg, ht, sq_nonneg (off π)])
  have hp : π s002 * π s111 = 0 := by linarith only [hd, h.nonneg, ht, sq_nonneg (off π)]
  have hn := h.norm
  have he := eliminate π
  unfold total at hn
  unfold off at ho
  have h₀ := h.nn s000
  have h₁ := h.nn s001
  have h₃ := h.nn s011
  have h₄ := h.nn s012
  refine ⟨by linarith only [h.nonneg, h.energy, hs], by linarith, by linarith,
    by linarith, by linarith, ?_⟩
  rcases mul_eq_zero.mp hp with h₂ | h₆
  · left; exact ⟨by linarith, h₂, by linarith⟩
  · right; exact ⟨h₆, by linarith, by linarith⟩

end
end FixT.Three
