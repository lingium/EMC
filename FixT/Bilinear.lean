module

public import FixT.Noise

/-! Positive noise cancels the linear coefficient of the disjoint kernel. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT.Cube
noncomputable section
variable {z g : ℝ} {V : Edge} {f h : Edge → ℝ}

def variance (z : ℝ) (V : Edge) (f : Edge → ℝ) :=
  pair z V f f - (bern z V f)^2

theorem variance_expansion (hz : 0 < z) (hz' : z < 1) (V : Edge) (f : Edge → ℝ) :
    variance z V f = ∑ S ∈ V.powerset.erase ∅, coeff z V f S ^ 2 := by
  rw [variance,parseval hz hz', ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset V)),
    coeff_empty, ← sq, add_sub_cancel_left]
  simp only [sq]

theorem noise_expansion (z θ : ℝ) (V : Edge) (f h : Edge → ℝ) :
    pair z V f (noise z θ V h) = bern z V f * bern z V h +
      ∑ S ∈ V.powerset.erase ∅, θ^#S * coeff z V f S * coeff z V h S := by
  rw [noise_pair, ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset V)),
    coeff_empty,coeff_empty,card_empty,pow_zero,one_mul]

theorem multiplier (hg : 0 ≤ g) (hg' : g ≤ 1/2) (d : ℕ) (hd : 0 < d) :
    0 ≤ (-g)^d + 3*g/2*(2/3)^d ∧
    (-g)^d + 3*g/2*(2/3)^d ≤ (1+3*g/2)*(2*g/3) := by
  cases d with
  | zero => omega
  | succ j =>
    have h : |(-g)^(j+1)| ≤ 3*g/2*(2/3)^(j+1) := by
      rw [abs_pow, abs_neg, abs_of_nonneg hg, pow_succ, pow_succ]
      have hh := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hg (show g ≤ 2/3 by linarith) j) hg
      linarith
    refine ⟨by linarith [(abs_le.mp h).1],?_⟩
    cases j with
    | zero => norm_num; nlinarith
    | succ j =>
      have h1 : (-g)^(j+1+1) ≤ g^2 := by
        apply le_trans (le_abs_self _)
        rw [abs_pow,abs_neg,abs_of_nonneg hg]
        exact pow_le_pow_of_le_one hg (by linarith) (by omega)
      have h2 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
        (by norm_num) (by omega : 2 ≤ j+1+1)
      linarith [mul_le_mul_of_nonneg_left h2 hg]

theorem weighted_mode (hg : 0 ≤ g) (hg' : g ≤ 1/2) (d : ℕ) (hd : 0 < d) (a b : ℝ) :
    (-g)^d*a*b + (3*g/2)*((2/3)^d*a*b) ≤ (1+3*g/2)*(g/6)*(a+b)^2 := by
  obtain ⟨hl,hu⟩ := multiplier hg hg' d hd
  linarith only [mul_nonneg hl (sq_nonneg (a-b)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (a+b))]

theorem positive_correction (hz : 0 < z) (hz' : z < 1) (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (V : Edge) (f h : Edge → ℝ) :
    pair z V f (noise z (-g) V h) + (3*g/2)*pair z V f (noise z (2/3) V h) ≤
      (1+3*g/2)*(bern z V f * bern z V h + g/6*variance z V (fun A => f A + h A)) := by
  rw [noise_expansion, noise_expansion, variance_expansion hz hz', mul_add (3*g/2)]
  have hsum := sum_le_sum (s := V.powerset.erase ∅) (fun S hs =>
    weighted_mode hg hg' #S (card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1))
      (coeff z V f S) (coeff z V h S))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  simp only [coeff_add]
  linarith only [hsum]

theorem disjoint_average (hz : 0 < z) (hz' : z < 1) (hg : 0 ≤ g) (hg' : g ≤ 1/2)
    (hgz : g*(1-z) = z) (hf : ∀ A ⊆ V, 0 ≤ f A) (hh : ∀ A ⊆ V, 0 ≤ h A) :
    pair z V f (disjointAvg g V h) / (1+3*g/2) ≤
      bern z V f * bern z V h + g/6*variance z V (fun A => f A + h A) := by
  have hpos : 0 ≤ pair z V f (noise z (2/3) V h) := by
    rw [pair, ← bern_const z V 0]
    exact bern_le hz.le hz'.le fun A ha => mul_nonneg (hf A ha)
      (noise_nonneg hz hz' (by norm_num) (by norm_num) hh A)
  have he : disjointAvg g V h = noise z (-g) V h :=
    funext fun _ => disjoint_noise hz hz' hgz V h _
  rw [he,div_le_iff₀ (by positivity), mul_comm _ (1+3*g/2)]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 3*g/2) hpos)).trans
    (positive_correction hz hz' hg hg' V f h)

end
end FixT.Cube
