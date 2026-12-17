module

public import FixT.TruncProduct

/-! Variational lower bounds from the product and the marked products. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc
noncomputable section

variable {V : Edge} {z g r R : ℝ} {w t : Weights} {i : ℕ}

def test (g : ℝ) (V : Edge) (t : Weights) (c : ℝ) (a : Weights) (A : Edge) :=
  c*density g V t A + ∑ i ∈ V, a i * marked g V t i A

theorem pair_test (z g : ℝ) (V : Edge) (f : Edge → ℝ) (t : Weights) (c : ℝ) (a : Weights) :
    pair z V f (test g V t c a) =
      c * pair z V f (density g V t) + ∑ i ∈ V, a i * pair z V f (marked g V t i) := by
  unfold test pair
  simp only [mul_add,mul_sum,mul_left_comm (f _) c,mul_left_comm (f _) (a _),bern_add,bern_mul]
  rw [bern_sum z V V (fun i A => a i * (f A * marked g V t i A))]
  simp only [bern_mul]

theorem test_second (he : g*(1-z) = z) (V : Edge) (t : Weights) (c : ℝ) (a : Weights) :
    pair z V (test g V t c a) (test g V t c a) =
      denom g V t * (c^2 + g * ∑ i ∈ V, a i ^ 2) := by
  have h₀ : pair z V (test g V t c a) (density g V t) = c * denom g V t := by
    rw [pair_comm,pair_test,density_second he,sum_eq_zero,add_zero]
    exact fun i hi => by rw [density_marked he hi, mul_zero]
  have h₁ (i : ℕ) (hi : i ∈ V) : pair z V (test g V t c a) (marked g V t i) =
      a i * (g*denom g V t) := by
    rw [pair_comm,pair_test,pair_comm z V (marked g V t i) (density g V t),density_marked he hi,
      mul_zero,zero_add,sum_eq_single_of_mem i hi,marked_second he hi]
    exact fun j hj hne => by rw [marked_orthogonal he hi hj hne.symm,mul_zero]
  rw [pair_test,h₀,sum_congr rfl (fun i hi => congrArg (fun x => a i*x) (h₁ i hi))]
  simp only [← mul_assoc,← sq,← sum_mul]
  ring

theorem moment_nonneg (hz : 0 ≤ z) (hz' : z ≤ 1) (g : ℝ) (V : Edge) (w : Weights) (r : ℝ) :
    0 ≤ moment z g V w r :=
  (bern_const z V 0).ge.trans (bern_le hz hz' (fun _ _ => sq_nonneg _))

theorem denom_pos (hg : 0 ≤ g) (V : Edge) (t : Weights) : 0 < denom g V t :=
  prod_pos fun _ _ => by positivity

theorem denom_exp (hg : 0 ≤ g) (V : Edge) (w : Weights) :
    denom g V w ≤ Real.exp (variance g V w) := by
  rw [variance,mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem truncate_dual (hz : 0 ≤ z) (hz' : z ≤ 1) (hg : 0 ≤ g)
    {L : Edge → ℝ} {M : ℝ}
    (hpos : ∀ A ⊆ V, r < lin g V w A → 0 ≤ L A)
    (hp : pair z V (fun A => r-lin g V w A) L = M)
    (hs : pair z V L L = denom g V t * M) :
    M ≤ denom g V t * moment z g V w r := by
  let D := denom g V t
  have hD : 0 < D := denom_pos hg V t
  have h : 2*D*pair z V (fun A => r-lin g V w A) L ≤
      D^2*moment z g V w r + pair z V L L := by
    rw [pair,pair,moment,← bern_mul,← bern_mul,← bern_add]
    apply bern_le hz hz'
    intro A ha
    rcases le_or_gt (lin g V w A) r with hle|hlt
    · rw [max_eq_left (sub_nonneg.mpr hle)]
      linarith only [sq_nonneg (D*(r-lin g V w A)-L A)]
    · have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (hpos A ha hlt)
      linarith only [mul_nonpos_of_nonneg_of_nonpos hD.le hh,sq_nonneg (L A),
        mul_nonneg (sq_nonneg D) (sq_nonneg (max (r-lin g V w A) 0))]
  rw [hp,hs] at h
  apply le_of_mul_le_mul_left _ hD
  change _ ≤ D * (D * _)
  change 2*D*M ≤ D^2 * _ + D*M at h
  linarith only [h]

theorem product_floor (hz : 0 ≤ z) (hz' : z ≤ 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hw : ∀ i ∈ V, |w i| ≤ 1) (hr : 0 ≤ r) :
    (r+variance g V w)^2 ≤ denom g V w * moment z g V w r := by
  let R := r+variance g V w
  have hR : 0 ≤ R := add_nonneg hr (mul_nonneg hg (sum_nonneg fun _ _ => sq_nonneg _))
  apply truncate_dual hz hz' hg (L := fun A => R*density g V w A)
  · exact fun A _ _ => mul_nonneg hR (density_pos hg hg' hw A)
  · rw [pair_comm,pair]
    simp only [mul_assoc,bern_mul]
    have hp := density_pair he V w w r
    rw [pair_comm,pair,target] at hp
    rw [hp]
    simp only [R,variance,sq]
  · have h₂ := density_second he V w
    rw [pair] at h₂
    rw [pair]
    simp only [mul_mul_mul_comm R _ R,bern_mul,h₂]
    unfold R
    ring

theorem floor_exp (hz : 0 ≤ z) (hz' : z ≤ 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hw : ∀ i ∈ V, |w i| ≤ 1) (hr : 0 ≤ r) :
    (r+variance g V w)^2 * Real.exp (-variance g V w) ≤ moment z g V w r := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (moment ..)]
  exact (product_floor hz hz' he hg hg' hw hr).trans
    (mul_le_mul_of_nonneg_right (denom_exp hg V w) (moment_nonneg hz hz' ..))

theorem corrected_lower (hz : 0 ≤ z) (hz' : z ≤ 1) (he : g*(1-z) = z) (hg : 0 ≤ g)
    (V : Edge) (w t : Weights) (r : ℝ)
    (h : ∀ A ⊆ V, r < lin g V w A →
      0 ≤ test g V t (target g V w t r) (gain g (target g V w t r) w t) A) :
    let R := target g V w t r
    R^2 + g * ∑ i ∈ V, (gain g R w t i)^2 ≤ denom g V t * moment z g V w r := by
  let R := target g V w t r
  let a := gain g R w t
  refine truncate_dual hz hz' hg h ?_ (test_second he V t R a)
  rw [pair_test,density_pair he]
  change R*R + (∑ i ∈ V, a i * pair z V _ (marked g V t i)) = R^2 + g * ∑ i ∈ V, a i ^ 2
  rw [sq R,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [marked_pair he hi]
  change a i * (g*a i) = _
  ring

end
end FixT.Trunc
