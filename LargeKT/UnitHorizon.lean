module

public import LargeKT.UnitTrials

/-!
# Finite-horizon comparison at a positive cutoff

The argument does not divide by the probability of the selected half-line. Its
conclusion controls a closed set separated from the discontinuity at zero.
-/

@[expose] public section

open Set Real

namespace LargeKT.Canonical

noncomputable section

private theorem finite_gain {H d : ℝ → ℝ} {L gap : ℝ} (hL : 2 ≤ L)
    (h0 : 0 ≤ H 0) (hd : ∀ s, 0 ≤ s → HasDerivAt H (d s) s)
    (hpos : ∀ s ∈ Icc (0:ℝ) L, 0 ≤ d s)
    (hgap : ∀ s ∈ Icc (1:ℝ) 2, gap ≤ d s) : gap ≤ H L := by
  have hmono : MonotoneOn H (Icc 0 L) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := d)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx).1).hasDerivWithinAt)
      (fun x hx => hpos x (interior_subset hx))
  have hs (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :
      HasDerivAt (fun s => H s - gap*s) (d x - gap) x := by
    simpa only [mul_one] using! (hd x (zero_le_one.trans hx.1)).sub ((hasDerivAt_id' x).const_mul gap)
  have hmono' : MonotoneOn (fun s => H s - gap*s) (Icc 1 2) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun x => d x - gap)
      (fun x hx => (hs x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hs x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (hgap x (interior_subset hx)))
  have h1 := hmono (by simp; linarith : (0:ℝ) ∈ Icc 0 L)
    (show (1:ℝ) ∈ Icc 0 L from ⟨zero_le_one, one_le_two.trans hL⟩) zero_le_one
  have h2 := hmono' (left_mem_Icc.mpr one_le_two) (right_mem_Icc.mpr one_le_two) one_le_two
  have h3 := hmono (show (2:ℝ) ∈ Icc 0 L from ⟨by norm_num,hL⟩)
    (right_mem_Icc.mpr (by linarith)) hL
  linarith

private theorem finite_comparison {T t K k : ℝ → ℝ} {V D ε L C : ℝ}
    (hV : 0 ≤ V) (hV' : V ≤ 1) (hD : 0 ≤ D) (he : 0 ≤ ε) (hL : 2 ≤ L) (hC : 0 ≤ C)
    (h0 : T 0 ≤ C) (hK0 : K 0 = 0)
    (hT : ∀ s, 0 ≤ s → HasDerivAt T (t s) s) (hK : ∀ s, 0 ≤ s → HasDerivAt K (k s) s)
    (hF : ∀ s ∈ Icc 0 L, t s - k s * T s ≤ C*(V+ε))
    (hlower : ∀ s, 0 ≤ s → s + V*(Real.exp (-s)-1) + D*unitDeficit s ≤ K s) :
    T L * Real.exp (-K L) ≤ C * (Real.exp V + ε*L - varianceGap V D) := by
  let U := fun s => -s + V*(1-Real.exp (-s))
  let H := fun s => C*(Real.exp (V*(1-Real.exp (-s))) + ε*s) - T s*Real.exp (-(K s))
  let d := fun s => C*(V*Real.exp (U s)+ε) - (t s - k s*T s)*Real.exp (-(K s))
  have hbase : 0 ≤ H 0 := by simpa [H, hK0] using sub_nonneg.mpr h0
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt H (d s) s := by
    have he' : HasDerivAt (fun s => ε*s) ε s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul ε
    exact (((poisson_majorant_deriv V s).add he').const_mul C).sub
      (tilted_deriv (hT s hs) (hK s hs))
  have haux (s : ℝ) (hs : s ∈ Icc 0 L) :
      C * (V * Real.exp (U s) * (1 - Real.exp (-(D * unitDeficit s)))) ≤ d s := by
    have h1 : Real.exp (-(K s)) ≤ Real.exp (U s) * Real.exp (-(D * unitDeficit s)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold U
      linarith [hlower s hs.1]
    have hKpos : 0 ≤ K s := by
      have h2 : 0 ≤ unitExponent s := by unfold unitExponent; linarith [Real.add_one_le_exp (-s)]
      have h3 := mul_nonneg (sub_nonneg.mpr hV') hs.1
      have h4 := mul_nonneg hV h2
      unfold unitExponent at h4
      linarith [hlower s hs.1, mul_nonneg hD (unitDeficit_nonneg hs.1)]
    have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hKpos)
    have h3 := mul_le_mul_of_nonneg_right (hF s hs) (Real.exp_pos (-K s)).le
    unfold d
    linarith only [h3, mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hV),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hC he)]
  have hgain : C * varianceGap V D ≤ H L := by
    refine finite_gain (d := d) hL hbase hd ?_ ?_
    · intro s hs
      exact le_trans (mul_nonneg hC (mul_nonneg (mul_nonneg hV (Real.exp_pos _).le)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hD (unitDeficit_nonneg hs.1))))))) (haux s hs)
    · intro s hs
      obtain ⟨h1,h2⟩ := hs
      have hp := zero_le_one.trans h1
      have hU : -2 ≤ U s := le_add_of_le_of_nonneg (neg_le_neg h2)
        (mul_nonneg hV (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))))
      have hJ := unitDeficit_strictMono.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hp) h1
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hC) (haux s ⟨hp,h2.trans hL⟩)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hU) hV)
        (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hJ hD))) _)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hD (unitDeficit_nonneg zero_le_one)))))
        (mul_nonneg hV (Real.exp_pos _).le)
  have hmax : Real.exp (V*(1-Real.exp (-L))) ≤ Real.exp V :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hV (by linarith [Real.exp_pos (-L)]))
  unfold H at hgain
  linarith only [hgain, mul_le_mul_of_nonneg_left hmax hC]

theorem Trial.Good.horizon {W : Trial} {V D δ ε L : ℝ}
    (h : W.Good V D δ) (hV : 0 ≤ V) (hV' : V ≤ 1) (hD : 0 ≤ D)
    (he : 0 ≤ ε) (hL : 2 ≤ L) :
    Real.exp (-δ - L*ε) - Real.exp (1-L) ≤
      W.event V ε * (Real.exp V + ε*L - varianceGap V D) := by
  obtain ⟨J,j,h0,hj,hlo,hmgf,hstop,hexp⟩ := h
  let K := fun s => (1-V)*s + J s
  let k := fun s => 1-V + j s
  let T := W.test V ε
  let t := W.testSlope V ε
  let C := Real.exp (L*ε) * W.event V ε
  have hs : 0 ≤ L := by linarith
  have hp := W.event_nonneg V ε
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le hp
  have hT0 : T 0 ≤ C := by
    unfold T C
    rw [Trial.test_zero]
    exact le_mul_of_one_le_left hp (Real.one_le_exp_iff.mpr (mul_nonneg hs he))
  have hK0 : K 0 = 0 := by simp [K,h0]
  have hK (s : ℝ) (hs : 0 ≤ s) : HasDerivAt K (k s) s := by
    have h1 : HasDerivAt (fun s => (1-V)*s) (1-V) s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (1-V)
    exact h1.add (hj s hs)
  have hF (s : ℝ) (hs : s ∈ Icc 0 L) : t s - k s * T s ≤ C*(V+ε) := by
    refine (Trial.test_upper (hstop ε) (hexp ε s hs.1) hV he).trans ?_
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 he)
    unfold C
    exact le_trans (mul_le_mul_of_nonneg_right h1 (mul_nonneg (add_nonneg hV he) hp)) (by ring_nf; exact le_rfl)
  have hlower (s : ℝ) (hs : 0 ≤ s) : s + V*(Real.exp (-s)-1) + D*unitDeficit s ≤ K s := by
    have h1 := hlo s hs
    unfold K
    unfold unitExponent at h1
    linarith
  have hu := finite_comparison (T := T) (t := t) hV hV' hD he hL hC hT0 hK0
    (fun s _ => Trial.test_deriv W V ε s) hK hF hlower
  have h1 : Real.exp (K L - δ) ≤ T L + Real.exp (L*ε) := Trial.test_lower hs (hmgf L hs)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(K L))).le
  rw [← Real.exp_add, show K L - δ + -K L = -δ by ring, add_mul] at h2
  have h3 : Real.exp (-(K L)) ≤ Real.exp (1-L) := by
    apply Real.exp_le_exp.mpr
    linarith [hlower L hs, mul_nonneg hD (unitDeficit_nonneg hs), mul_nonneg hV (Real.exp_pos (-L)).le]
  unfold C at hu
  rw [Real.exp_sub, sub_le_iff_le_add, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hu,h2,mul_le_mul_of_nonneg_left h3 (Real.exp_pos (L*ε)).le]

theorem varianceGap_nonnegative {V D : ℝ} (hV : 0 ≤ V) (hD : 0 ≤ D) : 0 ≤ varianceGap V D :=
  mul_nonneg (mul_nonneg hV (Real.exp_pos _).le) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hD (unitDeficit_nonneg zero_le_one)))))

theorem horizon_factor_nonnegative {V D ε L : ℝ} (hV : 0 ≤ V)
    (he : 0 ≤ ε) (hL : 2 ≤ L) :
    0 ≤ Real.exp V + ε*L - varianceGap V D := by
  have h1 : varianceGap V D ≤ V := by
    refine (mul_le_of_le_one_right (mul_nonneg hV (Real.exp_pos (-2)).le)
      (show 1-Real.exp (-(D*unitDeficit 1)) ≤ 1 by linarith [Real.exp_pos (-(D*unitDeficit 1))])).trans ?_
    exact mul_le_of_le_one_right hV (Real.exp_le_one_iff.mpr (by norm_num))
  linarith [Real.add_one_le_exp V, mul_nonneg he (by linarith : 0 ≤ L)]

end

end LargeKT.Canonical

