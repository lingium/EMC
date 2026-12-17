module

public import FixT.Score
public import Mathlib.Tactic.IntervalCases

/-! Nonconstant mass forced by the two-row inequality. The scalar implication
also applies after passing to a limit of changing ground sets. -/

@[expose] public section
namespace FixT
noncomputable section
variable {s : ℕ} {κ δ ℓ g y b r : ℝ}

def FailureConstraint (g κ δ : ℝ) :=
  g*κ/(1+3*g/2) ≤ κ*δ + g/6*((κ+δ)*(1-κ-δ))

theorem mass_comparison (hℓ : 0 < ℓ) (hb : b = 1-y)
    (h : FailureConstraint g (y*ℓ) (b*ℓ)) :
    g*(y/(1+3*g/2)-1/6) ≤ ℓ*(y*b-g/6) := by
  unfold FailureConstraint at h
  have he : y*ℓ + b*ℓ = ℓ := by rw [hb]; ring
  rw [sub_sub,he] at h
  apply (mul_le_mul_iff_left₀ hℓ).mp
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

def threshold (s : ℕ) : ℝ :=
  if s = 3 then 387/1000 else if s = 4 then 328/1000 else
  if s = 5 then 283/1000 else if s = 6 then 249/1000 else 221/1000

theorem low_parameter_margin (hs : 3 ≤ s) (hs' : s ≤ 7) :
    let y := x (s+1)
    let b := baseMass s
    let g := p s
    0 < y*b-g/6 ∧ threshold s * (y*b-g/6) < g*(y/(1+3*g/2)-1/6) := by
  interval_cases s <;> norm_num [threshold,x,baseMass,p,q]

theorem high_parameter_mass (hs : 8 ≤ s) : baseMass s < 39/100 := by
  have h₁ := (LogComparison.parameter_ranges (by omega : 4 ≤ s)).2.2.2
  have hh : (8:ℝ) ≤ s := by exact_mod_cast hs
  have hp : p s ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) hh
  unfold Bernstein.bhi at h₁
  nlinarith [sq_nonneg (1/8-p s)]

theorem mass_gap (hs : 3 ≤ s) (hℓ : 0 < ℓ)
    (h : FailureConstraint (p s) (x (s+1)*ℓ) (baseMass s*ℓ)) :
    if s ≤ 7 then threshold s < ℓ else 7/5 * p s < ℓ := by
  have hg := (probs hs).1
  have hx : x (s+1) = 1 - baseMass s := by simp [baseMass,x]
  have hm := mass_comparison hℓ (show baseMass s = 1-x (s+1) by rw [hx]; ring) h
  split
  · rename_i hs'
    obtain ⟨hpos,hlo⟩ := low_parameter_margin hs hs'
    exact (mul_lt_mul_iff_left₀ hpos).mp (hlo.trans_le hm)
  · have hh : (8:ℝ) ≤ s := by exact_mod_cast (show 8 ≤ s by omega)
    have hp : p s ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) hh
    have hb := high_parameter_mass (by omega : 8 ≤ s)
    have hi : x (s+1)*baseMass s-p s/6 < 238/1000 := by rw [hx]; nlinarith
    have hl : 7/5*(238/1000) < x (s+1)/(1+3*p s/2)-1/6 := by
      rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
      linarith
    apply (mul_lt_mul_iff_left₀ (by norm_num : (0:ℝ) < 238/1000)).mp
    linarith only [mul_lt_mul_of_pos_left hl hg, hm, mul_lt_mul_of_pos_left hi hℓ]

end
end FixT
