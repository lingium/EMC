module

public import FixT.Linear

/-! First four moments of weighted Bernoulli sums, with arbitrary real coefficients. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT.Cube
noncomputable section
variable {g z : ℝ} {V : Edge} {i : ℕ}

theorem lin_rec (hi : i ∉ V) (z g : ℝ) (w : ℕ → ℝ) (F : ℝ → ℝ) :
    bern z (insert i V) (fun A => F (lin g (insert i V) w A)) =
      bern z V (fun A => (1-z)*F (lin g V w A - g*w i) + z*F (lin g V w A + w i)) := by
  rw [bern_insert hi]
  exact bern_congr fun _ ha => by rw [(lin_parts hi ha w g).1,(lin_parts hi ha w g).2]

theorem lin_mean (he : g*(1-z) = z) (w : ℕ → ℝ) (V : Edge) :
    bern z V (lin g V w) = 0 := by
  induction V using Finset.induction_on with
  | empty => simp [bern,lin]
  | @insert i V hi ih =>
    rw [lin_rec hi z g w (fun x => x)]
    refine Eq.trans (bern_congr ?_) ih
    intro A _
    linear_combination -w i * he

theorem lin_second (he : g*(1-z) = z) (w : ℕ → ℝ) (V : Edge) :
    bern z V (fun A => lin g V w A ^ 2) = g * ∑ i ∈ V, w i ^ 2 := by
  induction V using Finset.induction_on with
  | empty => simp [bern,lin]
  | @insert i V hi ih =>
    rw [lin_rec hi z g w (fun x => x^2)]
    apply Eq.trans (b := bern z V (fun A => lin g V w A^2 + g*w i^2))
    · apply bern_congr
      intro A _
      linear_combination ((g-1)*w i^2 - 2*lin g V w A*w i) * he
    rw [bern_add,bern_const,ih,sum_insert hi]
    ring

theorem lin_third (he : g*(1-z) = z) (w : ℕ → ℝ) (V : Edge) :
    bern z V (fun A => lin g V w A ^ 3) = (1-g)*g * ∑ i ∈ V, w i ^ 3 := by
  induction V using Finset.induction_on with
  | empty => simp [bern,lin]
  | @insert i V hi ih =>
    rw [lin_rec hi z g w (fun x => x^3)]
    apply Eq.trans (b := bern z V (fun A =>
      lin g V w A^3 + (3*g*w i^2)*lin g V w A + (1-g)*g*w i^3))
    · apply bern_congr
      intro A _
      linear_combination (-3*(lin g V w A)^2*w i + 3*(g-1)*lin g V w A*w i^2 -
        (g^2-g+1)*w i^3) * he
    rw [bern_add,bern_add,bern_mul,lin_mean he,bern_const,ih,sum_insert hi]
    ring

theorem lin_fourth (he : g*(1-z) = z) (w : ℕ → ℝ) (V : Edge) :
    bern z V (fun A => lin g V w A ^ 4) =
      3*(g * ∑ i ∈ V, w i ^ 2)^2 + g*(1-4*g+g^2) * ∑ i ∈ V, w i ^ 4 := by
  induction V using Finset.induction_on with
  | empty => simp [bern,lin]
  | @insert i V hi ih =>
    rw [lin_rec hi z g w (fun x => x^4)]
    apply Eq.trans (b := bern z V (fun A =>
      lin g V w A^4 + (6*g*w i^2)*(lin g V w A)^2 + (4*(1-g)*g*w i^3)*lin g V w A +
        g*(1-g+g^2)*w i^4))
    · apply bern_congr
      intro A _
      linear_combination (-4*(lin g V w A)^3*w i + 6*(g-1)*(lin g V w A)^2*w i^2 -
        4*(g^2-g+1)*lin g V w A*w i^3 + (g-1)*(g^2+1)*w i^4) * he
    rw [bern_add,bern_add,bern_add,bern_mul,bern_mul,lin_mean he,
      lin_second he,bern_const,ih,sum_insert hi,sum_insert hi]
    ring

theorem lin_mixed (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (w u : ℕ → ℝ) (V : Edge) :
    pair z V (lin g V w) (lin g V u) = g * ∑ i ∈ V, w i * u i := by
  rw [lin_integrate hz hz' he,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have heq : bern z (V.erase i) (diff i (lin g V u)) = (1+g)*u i := by
    refine Eq.trans (bern_congr ?_) (bern_const ..)
    intro A ha
    obtain ⟨h₁,h₂⟩ := lin_parts (notMem_erase i V) ha u g
    rw [insert_erase hi] at h₁ h₂
    rw [diff,h₂,h₁]; ring
  rw [heq]
  linear_combination -(w i*u i) * he

end
end FixT.Cube
