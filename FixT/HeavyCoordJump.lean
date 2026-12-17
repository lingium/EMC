module

public import FixT.HeavyCoordScalar

/-! Difference of squares in the spectral gap form, with a free multiplier. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube
namespace FixT.Heavy
noncomputable section

variable {z g : ℝ} {V : Edge}

theorem jumps (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (c r : ℝ) (f e : Edge → ℝ)
    (hf : ∀ A ⊆ V, f A * f A = f A) (h₀ : ∀ A ⊆ V, e A * e A = e A)
    (hd : ∀ A ⊆ V, e A * f A = 0) :
    4*r*(c*pair z V f (disjointAvg g V (fun A => e A+c*f A)) -
      ((1-g^2)*c*bern z V f*(bern z V e+c*bern z V f)+g^2*c^2*bern z V f)) ≤
    g*(1+g)*(bern z V e+(1-r)^2*c^2*bern z V f -
      (bern z V e+c*bern z V f-r*c*bern z V f)^2) := by
  let a := (1-r)*c
  let x := fun A => e A+a*f A
  have hff : pair z V f f = bern z V f := bern_congr hf
  have hef : pair z V e f = 0 := (bern_congr hd).trans (bern_const ..)
  have hxx : pair z V x x = bern z V e+a^2*bern z V f := by
    rw [← bern_mul,← bern_add,pair]
    refine bern_congr fun A ha => ?_
    unfold x
    linear_combination h₀ A ha + 2*a*hd A ha + a^2*hf A ha
  have hgf : gapForm z g V x f = gapForm z g V e f+a*gapForm z g V f f := by
    simp only [gapForm,pair,x,add_mul,mul_assoc,bern_add,bern_mul]
    ring
  have hp : pair z V f (disjointAvg g V (fun A => e A+c*f A)) =
      pair z V f (disjointAvg g V e)+c*pair z V f (disjointAvg g V f) := by
    unfold pair disjointAvg
    rw [← bern_mul,← bern_add]
    apply bern_congr
    intro A _
    rw [bern_add,bern_mul]
    ring
  have h := gap_square hz hz' he hg hg' V x f (-r*c)
  rw [hgf,variance,hxx,show bern z V x = bern z V e+a*bern z V f by rw [← bern_mul,← bern_add]] at h
  unfold gapForm a at h
  rw [hff,hef,self_adjoint hz hz' he V e f] at h
  rw [hp]
  linarith only [h]

theorem jump_scale {q : ℝ} (hq : (1+g)*q = 1) (c r f e p : ℝ) :
    q^2 * (4*r*(p-((1-g^2)*c*f*(e+c*f)+g^2*c^2*f)) -
      g*(1+g)*(e+(1-r)^2*c^2*f-(e+c*f-r*c*f)^2)) =
    4*r*(q^2*p-((1-g^2)*c*(q*f)*(q*e+c*(q*f))+(g*q)*g*c^2*(q*f))) -
      g*((q*e)+(1-r)^2*c^2*(q*f)-(1+g)*(q*e+c*(q*f)-r*c*(q*f))^2) := by
  linear_combination -g*q*(e+(1-r)^2*c^2*f)*hq

variable {s i : ℕ} {T : Table}

theorem jump_rate (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Down V i) {r : ℝ} (hr : 0 < r) :
    let g := p s
    let c := odds s
    let t := T.downSize s V i
    let η := T.eta (s+1) V i
    let β := T.beta (s+1) V i
    4*r*T.rate s V 1 i ≤ (1-g^2)*(4*r*((1-g^2)*c*η*t+p (s+1)*g*c^2*η) +
      g*(β+(1-r)^2*c^2*η-(1+g)*(t-r*c*η)^2)) := by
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
    · have h' : ¬T.dropLow i A := fun hd => hd.2 (ht.extend A (ha.trans (erase_subset ..)) i hi h.1)
      rw [show f A = 0 from flag_not _ h',mul_zero]
    rw [show e A = 0 from flag_not _ h,zero_mul]
  have h := jumps hz hz' hg hgp.le hgl (odds s) r f e hff hee hef
  have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (q (s+1))) (sub_nonpos.mpr h)
  have hq : p s*q (s+1) = p (s+1) := by
    rw [← hg,show q (s+1) = 1-p (s+1) by linarith [(probs (by omega : 3 ≤ s+1)).2.2],hg]
  rw [jump_scale (bias_inverse hs),hq] at hh
  have hb := hd.rate_upper hs hu ht hi (θ := 1) zero_le_one le_rfl
  have hd' := sub_nonneg.mpr (pow_le_one₀ hgp.le hgl (n := 2))
  have he : (1-p s)*q (s+1) = (1-p s^2)*q (s+1)^2 := by
    linear_combination -(1-p s)*q (s+1)*bias_inverse hs
  rw [he] at hb
  dsimp only [Table.downSize,Table.beta,Table.eta,prob]
  unfold W e f at hh
  unfold Table.loss Table.dies at hb
  linarith only [mul_nonpos_of_nonneg_of_nonpos hd' hh,mul_le_mul_of_nonneg_left hb hr.le]

end
end FixT.Heavy
