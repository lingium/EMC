module

public import FixT.TruncCap
public import FixT.Mixed

/-! A mixed-moment bound charged only to negative coordinates, with an
explicit tolerance for imperfect deletion optimality. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc
noncomputable section

def coeff₀ (s : ℕ) := (1-p s^2)*chiMax s
def coeff₁ (s : ℕ) := (1-p s^2)^2*odds s/(1+odds s*p s^2)

variable {V : Edge} {T : Table} {s i : ℕ} {δ : ℝ}

private theorem eta_cap (hs : 3 ≤ s) (h : Standard (s+1) V T) (hi : i ∈ V)
    (hd : odds s*p s*T.eta (s+1) V i ≤ T.beta (s+1) V i + δ) :
    T.eta (s+1) V i ≤ (prob (s+1) V T.middleRow + p s*δ)/(1+odds s*p s^2) := by
  have hc := odds_pos hs
  rw [le_div_iff₀ (by positivity)]
  linarith only [Table.cost_middle hs hi h.extend,mul_le_mul_of_nonneg_left hd (probs hs).1.le]

theorem jump_refined (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Down V i) :
    let g := p s
    let C := odds s
    let m := T.beta (s+1) V i + C*T.eta (s+1) V i
    q (s+1)^2*T.directional s V i ≤ m*((1-g^2)*C*T.eta (s+1) V i + chiMax s) := by
  have hh := hd.signed hs hu h hi
  have h₁ := Table.jump_bound hs h.extend hi
  have ht : 3 ≤ s+1 := by omega
  have hβ : 0 ≤ T.beta (s+1) V i := mul_nonneg (probs ht).2.1.le (prob_bounds ht _ _).1
  have hη : 0 ≤ T.eta (s+1) V i := mul_nonneg (probs ht).2.1.le (prob_bounds ht _ _).1
  have h₂ := mul_le_mul_of_nonneg_right (le_max_left (p (s+1)*p s*odds s) (p s/4))
    (mul_nonneg (odds_pos hs).le hη)
  have h₃ := mul_le_mul_of_nonneg_right (le_max_right (p (s+1)*p s*odds s) (p s/4)) hβ
  dsimp only at h₁ ⊢
  have hg := (probs hs).1
  unfold chiMax
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (q (s+1))),h₁,h₂,h₃,
    show 0 ≤ p s*(1+p s)*T.beta (s+1) V i ^ 2 by positivity]

theorem point_rate (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Down V i → odds s*p s*T.eta (s+1) V i ≤ T.beta (s+1) V i + δ) :
    let w := Cube.slope (p (s+1)) V (T.J s) i
    let C := coeff₀ s + coeff₁ s * (prob (s+1) V T.middleRow + p s*δ);
    -(min w 0)^2*C ≤ (1-p s^2)*q (s+1)^2*(w*T.directional s V i) := by
  have ht : 3 ≤ s+1 := by omega
  have hc := odds_pos hs
  obtain ⟨_,_,_,hg,hg'⟩ := conditional_bias hs
  have hh := sub_nonneg.mpr (pow_le_one₀ hg.le hg' (n := 2))
  dsimp only
  rcases h.unate i hi with hdir|hdir
  · obtain ⟨hw,hz⟩ := hdir.signed hs hu h hi
    rw [min_eq_right hw,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_mul]
    positivity
  let m := T.beta (s+1) V i + odds s*T.eta (s+1) V i
  have hm : 0 ≤ m := add_nonneg (mul_nonneg (probs ht).2.1.le (prob_bounds ht _ _).1)
    (mul_nonneg hc.le (mul_nonneg (probs ht).2.1.le (prob_bounds ht _ _).1))
  have hw : Cube.slope (p (s+1)) V (T.J s) i = -m := hdir.weight ht _
  have he := eta_cap hs h hi (hd hdir)
  have hh' : (1-p s^2)*((1-p s^2)*odds s*T.eta (s+1) V i+chiMax s) ≤
      coeff₀ s + coeff₁ s*(prob (s+1) V T.middleRow+p s*δ) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left he (mul_nonneg hh hc.le)) _) hh) _
    exact le_of_eq (by unfold coeff₀ coeff₁; ring)
  rw [hw,min_eq_left (neg_nonpos.mpr hm)]
  have hx := jump_refined hs hu h hi hdir
  dsimp only at hx
  unfold m at *
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hh hm),
    mul_le_mul_of_nonneg_left hh' (sq_nonneg (T.beta (s+1) V i+odds s*T.eta (s+1) V i))]

theorem mixed_cap (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hd : ∀ i ∈ V, T.Down V i →
      odds s*p s*T.eta (s+1) V i ≤ T.beta (s+1) V i + δ) :
    -T.mixed s V ≤ (coeff₀ s + coeff₁ s*(prob (s+1) V T.middleRow+p s*δ)) *
      negative (p s) V (Cube.slope (p (s+1)) V (T.J s)) := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  have hq := (probs (show 3 ≤ s+1 by omega)).2.2
  have hh := sum_le_sum (s := V) fun i hi => point_rate hs hu h hi (hd i hi)
  rw [← sum_mul,sum_neg_distrib,← mul_sum] at hh
  rw [Table.mixed,first_eq_lin hz hz' he]
  have hgrad := gradient_formula hz hz' he hg V (Cube.slope (p (s+1)) V (T.J s)) (T.J s)
  change pair _ _ _ (fun A => T.J s A * T.Z s V A) =
    (1-p s)*p (s+1) * ∑ i ∈ V, Cube.slope (p (s+1)) V (T.J s) i * T.directional s V i at hgrad
  have hid : (1-p s)*p (s+1) = (1-p s^2)*p s*q (s+1)^2 := by
    rw [show q (s+1) = 1-p (s+1) by linarith]
    linear_combination (-(1-p s)*(1+p s*(1-p (s+1)))) * he
  rw [hgrad,hid,negative]
  linarith only [mul_le_mul_of_nonneg_left hh hg.le]

end
end FixT.Trunc
