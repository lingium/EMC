module

public import FixT.TruncShift

/-! The angular estimate applies to every finite legal table. Its mean,
second moment and mixed moment are the actual finite sums, so the estimate
can be passed to scalar limits without any extra convergence rate. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc.Angle
noncomputable section
variable {s : ℕ} {T : Table} {V : Edge} {P : Angle} {k U : ℝ}

theorem unshifted_mean (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hU : 0 < U) (hp : P.Valid) (hτ : P.τ = 0) (W : Edge → ℝ) :
    prob (s+1) V T.middleRow * P.reserve (1-x s) ≤
      bern (p (s+1)) V (fun A => P.cert (W A) (scaledZ T s V U A) (T.F s A)) := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have hx : 0 ≤ x s := by linarith only [(phase_bounds hs).1]
  have hc := c_pos hs
  rw [prob,mul_comm,← bern_mul]
  apply bern_le hz.le hz'.le
  intro A ha
  by_cases hb : T.B A
  · have hzA : 0 ≤ scaledZ T s V U A :=
      mul_nonneg (by positivity) (z_nonneg hs hu h.legal h.nested ha hb)
    by_cases hk : T.K A
    · rw [f_on_high h.nested ha hk, flag_not _ (show ¬T.middleRow A from fun h => h.2 hk),mul_zero]
      exact (P.reserve_nonneg (by norm_num : (0:ℝ) ≤ 1) le_rfl).trans
        (P.unshifted hp hτ hzA (by norm_num) le_rfl _)
    rw [f_on_middle hb hk,flag_of _ (show T.middleRow A from ⟨hb,hk⟩),mul_one,
      show P.reserve (1-x s) = P.reserve (x s) by unfold reserve;ring]
    exact P.unshifted hp hτ hzA hx (by linarith) _
  rw [f_on_low hs h.nested ha hb,flag_not _ (show ¬T.middleRow A from fun h => hb h.1),mul_zero]
  exact P.zero_nonneg ..

theorem shifted_mean (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hU : 0 < U) (hp : P.Valid) (hk : 0 ≤ k) (hgap : 0 < ridge (p s)-k*U)
    (hτ : P.τ = k*prob (s+1) V T.middleRow) (hcut : P.m/P.l ≤ P.r) (W : Edge → ℝ) :
    -(P.loss*shiftCost (p s) (1-x s) U k (prob (s+1) V T.middleRow)) ≤
      bern (p (s+1)) V (fun A => P.cert (W A) (scaledZ T s V U A) (T.F s A)) := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have he := shift_expectation hs hu h hU hk hgap
  dsimp only at he
  rw [← neg_mul]
  apply le_trans (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr (P.loss_nonneg hp hcut)))
  rw [← bern_mul,← hτ]
  apply bern_le hz.le hz'.le
  intro A ha
  by_cases hb : T.B A
  · have hzA : 0 ≤ scaledZ T s V U A :=
      mul_nonneg (by positivity) (z_nonneg hs hu h.legal h.nested ha hb)
    have hF : 0 ≤ T.F s A ∧ T.F s A ≤ 1 := by
      by_cases hk : T.K A
      · rw [f_on_high h.nested ha hk]; norm_num
      rw [f_on_middle hb hk]
      constructor <;> linarith [(phase_bounds hs).1,c_pos hs]
    rw [mix]
    have hm := mul_le_mul_of_nonneg_left (P.shifted hp hcut hzA (W A)) hF.1
    linarith only [hm,mul_nonneg (sub_nonneg.mpr hF.2) (P.zero_nonneg (W A) (scaledZ T s V U A))]
  rw [f_on_low hs h.nested ha hb,zero_mul,mul_zero]
  exact P.zero_nonneg ..

def expense (P : Angle) (g c U k a : ℝ) :=
  if k = 0 then -(a * P.reserve c) else P.loss * shiftCost g c U k a

theorem finite_upper (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hU : 0 < U) (hp : P.Valid) (hk : 0 ≤ k)
    (hτ : P.τ = k*prob (s+1) V T.middleRow)
    (hlin : P.linZ = p s*(1-p s)/((1-x s)*U))
    (hcut : 0 < k → P.m/P.l ≤ P.r ∧ 0 < ridge (p s)-k*U) :
    let c := 1-x s
    let g := p s
    let w := weights T s V U
    let a := prob (s+1) V T.middleRow
    moment (p (s+1)) g V w P.r ≤ P.bound g (c*U) c (c*(1-T.meanJ s V))
      (U⁻¹*T.meanJ s V/g) (rest T s V U) (-(U⁻¹^2*T.mixed s V))
      (P.expense g c U k a) (variance g V w) := by
  dsimp only
  have hC := finite_common hs hU T V
  dsimp only at hC
  rw [← hlin] at hC
  apply P.angular_moment (conditional_bias hs).2.2.1 hC
  unfold expense
  split
  · rename_i he
    rw [neg_neg]
    exact unshifted_mean hs hu h hU hp (by rw [hτ,he,zero_mul]) _
  · rename_i he
    obtain ⟨hl,hg⟩ := hcut (lt_of_le_of_ne hk (Ne.symm he))
    exact shifted_mean hs hu h hU hp hk hg hτ hl _

end
end FixT.Trunc.Angle
