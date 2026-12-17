module

public import FixT.Negative

/-! Centered comparison of the two downward jumps. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube

namespace FixT
noncomputable section
variable {z g c : ℝ} {V : Edge}

theorem jump_pair (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (c : ℝ) (f e : Edge → ℝ)
    (hf : ∀ A ⊆ V, f A * f A = f A) (hd : ∀ A ⊆ V, e A * f A = 0) :
    c * pair z V f (disjointAvg g V (fun A => e A + c * f A)) ≤
      (1-g^2)*c*bern z V f*(bern z V e + c*bern z V f) +
        g^2*c^2*bern z V f + g*(1+g)/4 * variance z V e := by
  have hff : pair z V f f = bern z V f := bern_congr hf
  have hef : pair z V e f = 0 := (bern_congr hd).trans (bern_const ..)
  have h := gap_square hz hz' he hg hg' V e f (-c)
  unfold gapForm at h
  rw [hff,hef,self_adjoint hz hz' he V e f] at h
  have hp : pair z V f (disjointAvg g V (fun A => e A + c * f A)) =
      pair z V f (disjointAvg g V e) + c * pair z V f (disjointAvg g V f) := by
    unfold pair disjointAvg
    rw [← bern_mul,← bern_add]
    apply bern_congr
    intro A _
    rw [bern_add,bern_mul]
    ring
  rw [hp]
  linarith only [h]

theorem jump_scaling (he : g * z = 1-z)
    (f e c : ℝ) :
    z^2*((1-g^2)*c*f*(e+c*f) + g^2*c^2*f + g*(1+g)/4*(e-e^2)) =
      (1-g^2)*c*(z*f)*(z*e+c*(z*f)) + (1-z)*g*c^2*(z*f) + g/4*(z*e)*(1-(1+g)*(z*e)) := by
  linear_combination (g*z*c^2*f + g*z*e/4) * he

namespace Table

variable {s i : ℕ} {T : Table}

theorem jump_bound (hs : 3 ≤ s) (he : T.Extends V) (hi : i ∈ V) :
    let z := p (s+1)
    let q₀ := q (s+1)
    let g := p s
    let C := odds s
    let β := T.beta (s+1) V i
    let η := T.eta (s+1) V i
    q₀^2*C * pair z (V.erase i) (fun A => flag (T.dropLow i A))
        (disjointAvg g (V.erase i) (T.loss C i)) ≤
      (1-g^2)*C*η*(β+C*η) + z*g*C^2*η + g/4*β*(1-(1+g)*β) := by
  let f := fun A => flag (T.dropLow i A)
  let e := fun A => flag (T.dropHigh i A)
  let W := V.erase i
  obtain ⟨hz,hz',hg,hgp,hgl⟩ := conditional_bias hs
  have hff : ∀ A ⊆ W, f A * f A = f A := by
    intro A _
    by_cases h : T.dropLow i A <;> simp [f,flag,h]
  have hee : ∀ A ⊆ W, e A * e A = e A := by
    intro A _
    by_cases h : T.dropHigh i A <;> simp [e,flag,h]
  have hef : ∀ A ⊆ W, e A * f A = 0 := by
    intro A ha
    by_cases h : T.dropHigh i A
    · have h' : ¬T.dropLow i A := fun hd => hd.2 (he A (ha.trans (erase_subset ..)) i hi h.1)
      rw [show f A = 0 from flag_not _ h',mul_zero]
    rw [show e A = 0 from flag_not _ h,zero_mul]
  have h := jump_pair hz hz' hg hgp.le hgl (odds s) f e hff hef
  rw [variance,show pair (p (s+1)) W e e = bern (p (s+1)) W e from bern_congr hee] at h
  dsimp only
  have hq : q (s+1) = 1-p (s+1) := by linarith [(probs (show 3 ≤ s+1 by omega)).2.2]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (q (s+1)))).trans_eq ?_
  rw [jump_scaling (g := p s) (z := q (s+1)) (by rw [hq,hg]; ring), hq]
  unfold eta beta prob
  rw [hq]
  dsimp only [W,f,e]
  ring

end Table
end
end FixT
