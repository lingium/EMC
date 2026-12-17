module

public import FixT.MaxDrop

/-! A scalar variance inequality uniform over all coordinates. -/

@[expose] public section
open Filter Topology LargeKT LargeKT.Bridge Finset
namespace FixT
noncomputable section

variable {s : ℕ} {h : ℝ}

theorem odds_bound (hs : 3 ≤ s) : (1+p s)*(1+odds s) ≤ 3 := by
  rcases hs.eq_or_lt with he | he
  · subst s; norm_num [odds,x,q,p]
  exact (LogComparison.simple_ranges he).2.2.2.2.2.1.le

theorem variance_coeff (hs : 3 ≤ s) (hh : 1 ≤ h) :
    0 ≤ (1+p s)-p s*(1+p s)/(4*h)*(1+odds s) := by
  have hp : 0 < h := by linarith
  have hg := (probs hs).1
  rw [sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hh,hg,mul_le_mul_of_nonneg_left (odds_bound hs) hg.le,
    mul_le_mul_of_nonneg_left hh hg.le]

namespace Chain
variable (b : Chain s)

def cap (n : ℕ) := (b.peakAt n + |b.error n|)/(1+p s)

theorem cap_bounds (hs : 3 ≤ s) (n : ℕ) :
    0 ≤ b.cap n ∧ ∀ i ∈ b.V n, (b.T n).Down (b.V n) i →
      odds s * (b.T n).eta (s+1) (b.V n) i ≤ b.cap n := by
  have hg := (probs hs).1
  have h₀ : 0 ≤ b.peakAt n := by
    rcases (b.T n).peak_cases s (b.V n) with h | ⟨i,_,_,h⟩
    · exact h.ge
    · rw [peakAt,h]; exact (Table.downSize_bounds hs _ _ _).1
  unfold cap
  refine ⟨by positivity,?_⟩
  intro i hi hd
  rw [le_div_iff₀ (by positivity),mul_comm _ (1+p s),← mul_assoc]
  exact (b.cap_at hs n hi hd).trans (add_le_add le_rfl (le_abs_self _))

theorem cap_limit (hs : 3 ≤ s) : Converges b.cap (b.m/(1+p s)) := by
  have h := (((b.peak_limit hs).1.add b.vanishes.abs).div_const (1+p s))
  rwa [abs_zero,add_zero] at h

theorem translated_pos (hs : 3 ≤ s) (n : ℕ) (h : ℝ) :
    0 ≤ (b.T n).translated s (b.V n) h := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  refine (bern_const _ _ 0).ge.trans (bern_le hz.le hz'.le fun _ _ => ?_)
  exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one (odds_pos hs).le) (flag_nonneg _))
    (sq_nonneg _)

theorem finite_variance (hs : 3 ≤ s) (hu : Upper s) (hh : 1 ≤ h) (n : ℕ) :
    let g := p s
    let C := odds s
    let v := (b.T n).linearEnergy s (b.V n)
    let a := prob (s+1) (b.V n) (b.T n).middleRow
    (1+g)*(2*h*v-h^2*(1+C)*prob (s+1) (b.V n) (b.T n).zero) +
      (1/g-g)*(b.T n).meanJ s (b.V n)*(v+2*h*a) ≤
      (1+g*C+(1-g^2)*(b.cap n + chiMax s))*v + a*(g*(1+g)*h/4 + shiftPenalty g C h) := by
  have h₁ := shifted_variance hs hu (b.standard n) hh
  have h₂ := mixed_lower hs hu (b.standard n) _ (b.cap_bounds hs n).1 (b.cap_bounds hs n).2
  dsimp only at h₁ ⊢
  unfold Table.mixed at h₁
  linarith only [h₁,h₂,mul_nonneg (variance_coeff hs hh) (b.translated_pos hs n h)]

theorem middle_limit : Converges (fun n => prob (s+1) (b.V n) (b.T n).middleRow) b.a :=
  b.middle.congr' (Eventually.of_forall fun n => (Table.middle_prob _ (b.standard n).nested).symm)

theorem variance_limit (hs : 3 ≤ s) (hu : Upper s) (hh : 1 ≤ h) :
    let g := p s
    let C := odds s
    (1+g)*(2*h*b.v-h^2*(1+C)*(baseMass s*b.ell)) +
      (1-g^2)*rho s*b.ell*(b.v+2*h*b.a) ≤
      (1+g*C+(1-g)*b.m+(1-g^2)*chiMax s)*b.v +
        b.a*(g*(1+g)*h/4 + shiftPenalty g C h) := by
  let g := p s
  let C := odds s
  have hv := b.v_limit hs
  have hm := b.middle_limit
  have hl := (((hv.const_mul (2*h)).sub (b.levels.2.const_mul (h^2*(1+C)))).const_mul (1+g)).add
    (((b.mean_limit hs).const_mul (1/g-g)).mul (hv.add (hm.const_mul (2*h))))
  have hr := (((((b.cap_limit hs).add_const (chiMax s)).const_mul (1-g^2)).const_add
    (1+g*C)).mul hv).add (hm.mul_const (g*(1+g)*h/4+shiftPenalty g C h))
  have hh' := le_of_tendsto_of_tendsto hl hr
    (Eventually.of_forall fun n => b.finite_variance hs hu hh n)
  have hp : 0 < g := (probs hs).1
  have he₁ : (1/g-g)*(p s*rho s*b.ell) = (1-g^2)*rho s*b.ell := by
    change (1/g-g)*(g*rho s*b.ell) = _
    field_simp
  have he₂ : (1-g^2)*(b.m/(1+p s)+chiMax s) = (1-g)*b.m+(1-g^2)*chiMax s := by
    change (1-g^2)*(b.m/(1+g)+chiMax s) = _
    field_simp; ring
  rw [he₁,he₂,← add_assoc (1+g*C)] at hh'
  exact hh'

end Chain
end
end FixT
