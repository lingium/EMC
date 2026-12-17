module

public import FixT.ThreePoint

/-!
# Concentration of the first Fourier coefficients

The pair equation gives a lower bound for the fourth powers. Equivalently,
the sum of squared coefficients weighted by their shortfall from the point
bound is small. This formulation can be applied directly to either head.
-/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

variable {V S : Edge} {T : Table} {r : ℝ}

private theorem weighted_square {a b c x y : ℝ} (hr : 0 < r) (hr' : r ≤ 1/1000)
    (ha : |a| ≤ 8/9+r) (he : -x = b + a*c + y) :
    r*b^2 ≤ r*(64/81+5*r)*c^2 + 4*(x^2+y^2) := by
  have hsq : a^2 ≤ (8/9+r)^2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have hcoef : (1+r)*a^2 ≤ 64/81+5*r := by
    have hh : a^2 ≤ 64/81 + 3*r := by nlinarith
    have h₁ : a^2 ≤ 1 := by linarith
    linarith only [hh, hr, mul_le_mul_of_nonneg_left h₁ hr.le]
  have h₁ : r*(a*c+(x+y))^2 ≤ r*(1+r)*(a*c)^2 + (1+r)*(x+y)^2 := by
    linarith only [sq_nonneg (r*(a*c)-(x+y))]
  have h₂ : (1+r)*(x+y)^2 ≤ 4*(x^2+y^2) := by
    linarith only [mul_le_mul_of_nonneg_right (show 1+r ≤ 2 by linarith) (sq_nonneg (x+y)),
      sq_nonneg (x-y)]
  rw [show b = -(a*c+(x+y)) by linarith only [he], neg_sq]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hcoef (mul_nonneg hr.le (sq_nonneg c))]

private theorem Near.pair_control (h : Near r V T) (hs : S ∈ V.powersetCard 2) :
    r*(4*(∏ i ∈ S, linB V T i)^2) ≤
      r*(64/81+5*r)*(cb V T S)^2 +
      4*((coeff (p 3) V (zeroError V T) S)^2 + (triple V T S)^2) := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp hc
  obtain ⟨hi,hjs⟩ := insert_subset_iff.mp hs
  have hj := singleton_subset_iff.mp hjs
  have hbound : |4/9 + skew*(linB V T i + linB V T j)| ≤ 8/9+r := by
    rw [abs_le]
    constructor <;> linarith only [h.coord hi,h.coord hj]
  rw [prod_insert (by simp [hne]),prod_singleton,show
    4 * (linB V T i * linB V T j)^2 = (2*linB V T i * linB V T j)^2 by ring]
  exact weighted_square h.pos h.small hbound (zero_pair hi hj hne T)

def fourthWt (V : Edge) (T : Table) := ∑ i ∈ V, linB V T i^4

theorem Near.fourth (h : Near r V T) :
    2*((firstWt V T)^2 - fourthWt V T) ≤ (64/81)*secondWt V T + 145*r := by
  have hh := sum_le_sum (s := V.powersetCard 2) fun S hs => h.pair_control hs
  rw [← mul_sum,pairs_energy,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib] at hh
  have hw : secondWt V T ≤ 1 := by linarith only [(abs_le.mp h.weights.2).2,h.small]
  have h₀ := h.zero_bound
  have h₁ := h.triples
  apply le_of_mul_le_mul_left _ h.pos
  unfold secondWt at hw
  have hx := mul_le_mul_of_nonneg_left hw (sq_nonneg r)
  unfold firstWt secondWt fourthWt
  linarith only [hh,hx,h₀,h₁]

theorem Near.first_lower (h : Near r V T) : 9/50 ≤ firstWt V T := by
  linarith only [h.small,(abs_le.mp h.weights.1).1]

theorem Near.shortfall (h : Near r V T) :
    ∑ i ∈ V, linB V T i^2 * (8/81+r - linB V T i^2) ≤ 100*r := by
  have hw := abs_le.mp h.weights.1
  have hz := abs_le.mp h.weights.2
  have hw' : firstWt V T ≤ 1 := by linarith only [hw.2,h.small]
  have he : ∑ i ∈ V, linB V T i^2 * (8/81+r - linB V T i^2) =
      firstWt V T * (8/81+r) - fourthWt V T := by
    unfold firstWt fourthWt
    rw [sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  linarith only [h.fourth,hw.1,hw.2,hz.2,sq_nonneg (firstWt V T - 16/81),
    mul_le_mul_of_nonneg_right hw' h.pos.le,h.pos]

end
end FixT.Three
