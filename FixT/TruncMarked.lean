module

public import FixT.TruncDual

/-! Pointwise sign check for the one-sided truncation with clipped coefficients. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc
noncomputable section

variable {V : Edge} {z g h r R w t u D : ℝ}

/-- The admissible amplification begins at 9/8, even at the endpoint g = 1/3. -/
theorem amplification (hg : 0 ≤ g) (hh : 1/8 ≤ h) (hR : 1+g ≤ R) :
    0 ≤ (1+h)*R-1 ∧ 2*g ≤ (1+g)*((1+h)*R-1) := by
  have hr := mul_le_mul (show (9:ℝ)/8 ≤ 1+h by linarith) hR
    (by linarith) (by linarith)
  constructor
  · linarith
  · linarith only [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1+g), sq_nonneg (1-3*g)]

private theorem uncapped_rate (hg : 0 ≤ g) (hg' : g ≤ 1) (ht : |t| ≤ 1)
    (_hd : 0 ≤ D) (hd' : 2*g ≤ (1+g)*D) (hu : u = 1 ∨ u = -g) :
    0 ≤ D*(g+u^2)-g*t*(u+g*t) := by
  have ht₂ : t^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  rcases hu with rfl|rfl
  · have h₁ : t*(1+g*t) ≤ 1+g := by
      linarith only [hr,mul_le_mul_of_nonneg_left ht₂ hg]
    linarith only [hd',mul_le_mul_of_nonneg_left h₁ hg,
      mul_le_mul_of_nonneg_left hg' hg]
  · have h₁ : t*(-g+g*t) ≤ 2*g := by
      linarith only [mul_le_mul_of_nonneg_left ht₂ hg, mul_le_mul_of_nonneg_left hl hg]
    linarith only [mul_le_mul_of_nonneg_left hd' hg, mul_le_mul_of_nonneg_left h₁ hg]

theorem local_sign (hg : 0 ≤ g) (hg' : g ≤ 1) (hh : 1/8 ≤ h) (hR : 1+g ≤ R)
    (hw : |w| ≤ 1) (ht : |t| ≤ 1) (hc : t = min 1 ((1+h)*w)) (hu : u = 1 ∨ u = -g) :
    ((1+h)*R-1)*w*u*(1-t*u) ≤ (R*t-w*(1+g*t^2))*(u+g*t) := by
  let D := (1+h)*R-1
  obtain ⟨hd,hd'⟩ := amplification hg hh hR
  rcases le_total 1 ((1+h)*w) with ha | ha
  · rw [hc,min_eq_left ha]
    have h₁ : 0 ≤ R-w*(1+g) := by
      linarith only [hR,mul_le_mul_of_nonneg_right (abs_le.mp hw).2 (by positivity : 0 ≤ 1+g)]
    have hw' : 0 ≤ w := by
      by_contra! hw'
      linarith [mul_neg_of_pos_of_neg (show 0 < 1+h by linarith) hw']
    rcases hu with rfl|rfl
    · linarith only [mul_nonneg h₁ (by positivity : 0 ≤ 1+g)]
    · linarith only [mul_nonneg (mul_nonneg (mul_nonneg hd hw') hg) (by positivity : 0 ≤ 1+g)]
  · have hb := uncapped_rate hg hg' ht hd hd' hu
    have hwt : 0 ≤ w*t := by
      rw [hc,min_eq_right ha,mul_left_comm]
      exact mul_nonneg (by linarith) (mul_self_nonneg _)
    have he := mul_nonneg hwt hb
    rw [hc,min_eq_right ha] at he ⊢
    linarith only [he]

def capped (h : ℝ) (w : Weights) (i : ℕ) := min 1 ((1+h)*w i)

theorem test_sign (hg : 0 ≤ g) (hg' : g ≤ 1) (hh : 1/8 ≤ h) (hR : 1+g ≤ R)
    {w t : Weights} (hw : ∀ i ∈ V, |w i| ≤ 1) (ht : ∀ i ∈ V, |t i| ≤ 1)
    (hc : ∀ i ∈ V, t i = capped h w i) (A : Edge) (ha : 0 ≤ lin g V w A) :
    0 ≤ test g V t R (gain g R w t) A := by
  let D := (1+h)*R-1
  have hd : 0 ≤ D := (amplification hg hh hR).1
  have hp : 0 ≤ density g V t A := density_pos hg hg' ht A
  have hstep (i : ℕ) (hi : i ∈ V) : D * (w i * zeta g i A) * density g V t A ≤
      gain g R w t i * marked g V t i A := by
    have hh' := local_sign hg hg' hh hR (hw i hi) (ht i hi) (hc i hi)
      (show zeta g i A = 1 ∨ zeta g i A = -g by unfold zeta; split <;> simp)
    have hn := density_pos hg hg' (V := V.erase i) (t := t)
      (fun j hj => ht j (mem_erase.mp hj).2) A
    rw [density_split hi, gain, marked]
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hh' hn]
  have hs := sum_le_sum (s := V) fun i hi => hstep i hi
  rw [← sum_mul,← mul_sum] at hs
  exact add_nonneg (mul_nonneg (by linarith) hp)
    ((mul_nonneg (mul_nonneg hd ha) hp).trans hs)

/-- The corrected product lower bound, including the full positive numerator. -/
theorem product_linear (hz : 0 ≤ z) (hz' : z ≤ 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hh : 1/8 ≤ h) {w t : Weights}
    (hw : ∀ i ∈ V, |w i| ≤ 1) (ht : ∀ i ∈ V, |t i| ≤ 1)
    (hc : ∀ i ∈ V, t i = capped h w i) (hr : 0 ≤ r) (hR : 1+g ≤ target g V w t r) :
    let R := target g V w t r
    R^2 + g*∑ i ∈ V, (gain g R w t i)^2 ≤ denom g V t * moment z g V w r :=
  corrected_lower hz hz' he hg V w t r fun A _ ha =>
    test_sign hg hg' hh hR hw ht hc A (hr.trans ha.le)

end
end FixT.Trunc
