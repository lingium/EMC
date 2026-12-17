module

public import FixT.Sign

/-! Uniform lower estimate for the mixed moment from the decreasing coordinates. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {T : Table} {V : Edge} {s i : ℕ}

def chiMax (s : ℕ) := max (p (s+1)*p s*odds s) (p s/4)

theorem loss_scalar {z g C β η : ℝ} (hg : 0 ≤ g)
    (hc : 0 ≤ C) (hb : 0 ≤ β) (he : 0 ≤ η) :
    (1-g^2)*C*η*(β+C*η) + z*g*C^2*η + g/4*β*(1-(1+g)*β) ≤
      (β+C*η)*(C*η + max (z*g*C) (g/4)) := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (z*g*C) (g/4)) (mul_nonneg hc he)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (z*g*C) (g/4)) hb
  linarith only [h₁,h₂,show 0 ≤ g^2*C*η*(β+C*η) by positivity,
    show 0 ≤ g*(1+g)*β^2 by positivity]

theorem directional_bound (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hi : i ∈ V) (c : ℝ) (hc : 0 ≤ c)
    (hcap : T.Down V i → odds s * T.eta (s+1) V i ≤ c) :
    let w := Cube.slope (p (s+1)) V (T.J s) i;
    -(w^2 * (c+chiMax s)) ≤ (q (s+1))^2 * (w * T.directional s V i) := by
  obtain ⟨hp,hp',_,hg,_⟩ := conditional_bias hs
  have ht : 3 ≤ s+1 := by omega
  have hq := (probs ht).2.1
  have hC := odds_pos hs
  dsimp only
  rcases h.unate i hi with hdir | hdir
  · obtain ⟨hw,hd⟩ := hdir.signed hs hu h hi
    have hx : 0 ≤ chiMax s := le_trans (by positivity) (le_max_right ..)
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have he := hdir.signed hs hu h hi
  have hb : 0 ≤ T.beta (s+1) V i := mul_nonneg hq.le (prob_bounds ht _ _).1
  have hη : 0 ≤ T.eta (s+1) V i := mul_nonneg hq.le (prob_bounds ht _ _).1
  have hl := (Table.jump_bound hs h.extend hi).trans (loss_scalar hg.le hC.le hb hη)
  let m := T.beta (s+1) V i + odds s * T.eta (s+1) V i
  have hm : 0 ≤ m := add_nonneg hb (mul_nonneg hC.le hη)
  have hmain : q (s+1)^2 * T.directional s V i ≤ m*(c+chiMax s) := by
    have hle := mul_le_mul_of_nonneg_left (add_le_add_left (hcap hdir) (chiMax s)) hm
    unfold chiMax at hle ⊢
    unfold m at hle ⊢
    linarith only [hl,hle,mul_le_mul_of_nonneg_left he (sq_nonneg (q (s+1)))]
  have hw : Cube.slope (p (s+1)) V (T.J s) i = -m := hdir.weight ht _
  rw [hw]
  linarith only [mul_le_mul_of_nonneg_left hmain hm]

theorem mixed_lower (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (c : ℝ) (hc : 0 ≤ c) (hcap : ∀ i ∈ V, T.Down V i → odds s * T.eta (s+1) V i ≤ c) :
    -((1-p s^2)*(c+chiMax s)) * T.linearEnergy s V ≤
      pair (p (s+1)) V (first (p (s+1)) V (T.J s)) (fun A => T.J s A * T.Z s V A) := by
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  have hq := (probs (show 3 ≤ s+1 by omega)).2.1
  have hq' := (probs (show 3 ≤ s+1 by omega)).2.2
  have hsum := sum_le_sum (s := V) fun i hi => directional_bound hs hu h hi c hc (hcap i hi)
  rw [sum_neg_distrib,← sum_mul,← mul_sum] at hsum
  rw [Table.linearEnergy,energy_sum hz hz' he,first_eq_lin hz hz' he]
  have hgrad := gradient_formula hz hz' he hg V (Cube.slope (p (s+1)) V (T.J s)) (T.J s)
  change pair _ _ _ (fun A => T.J s A * T.Z s V A) =
    (1-p s)*p (s+1) * ∑ i ∈ V, Cube.slope (p (s+1)) V (T.J s) i * T.directional s V i at hgrad
  rw [hgrad]
  have heq : (1-p s)*p (s+1) = (1-p s^2)*p s*q (s+1)^2 := by
    rw [show q (s+1) = 1-p (s+1) by linarith]
    linear_combination (-(1-p s)*(1 + p s*(1-p (s+1)))) * he
  rw [heq]
  have hp := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hg.le hg' (n := 2))) hg.le
  linarith only [mul_le_mul_of_nonneg_left hsum hp]

end
end FixT
