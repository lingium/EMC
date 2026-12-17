module

public import FixT.Moments

/-! Conditional moments of a linear form on another colour class. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT.Cube
noncomputable section
variable {g z : ℝ} {A V : Edge} {w : ℕ → ℝ}

theorem row_linear (hg : g < 1) (w : ℕ → ℝ) (A V : Edge) {X : Edge} (hx : X ⊆ V \ A) :
    lin g V w X =
      (1-g^2)*lin (g/(1-g)) (V \ A) w X - g * lin g V w A := by
  rw [eq_sub_iff_add_eq]
  unfold lin
  rw [mul_sum,mul_sum,← sum_add_distrib]
  have h₁ : V \ A = V.filter (fun i => i ∉ A) := by ext; simp
  rw [h₁,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases ha : i ∈ A
  · have hn : i ∉ X := fun h => (mem_sdiff.mp (hx h)).2 ha
    simp [zeta,ha,hn]
    ring
  have hp := sub_pos.mpr hg
  by_cases hm : i ∈ X <;> simp [zeta,ha,hm] <;> field_simp <;> ring

theorem conditional_lin (hg : g < 1) (V : Edge) (w : ℕ → ℝ) (A : Edge) :
    disjointAvg g V (lin g V w) A = -g * lin g V w A := by
  have he : g/(1-g)*(1-g) = g := div_mul_cancel₀ _ (sub_pos.mpr hg).ne'
  have h := bern_congr (U := V \ A) (p := g) (fun _ hx => row_linear hg w A V hx)
  rw [bern_sub,bern_mul,lin_mean he,bern_const] at h
  exact h.trans (by ring)

theorem conditional_sq (hg : g < 1) (V : Edge) (w : ℕ → ℝ) (A : Edge) :
    disjointAvg g V (fun X => lin g V w X ^ 2) A =
      g^2*lin g V w A ^ 2 +
        g*(1-g^2)*((∑ i ∈ V, w i ^ 2) - lin g V (fun i => w i ^ 2) A) := by
  let U := V \ A
  let Y := lin (g/(1-g)) U w
  have he : g/(1-g)*(1-g) = g := div_mul_cancel₀ _ (sub_pos.mpr hg).ne'
  have h : disjointAvg g V (fun X => lin g V w X ^ 2) A =
      bern g U (fun X => (1-g^2)^2*Y X^2 -
        (2*(1-g^2)*g*lin g V w A)*Y X + g^2*lin g V w A^2) := by
    refine bern_congr fun X hx => ?_
    rw [row_linear hg w A V hx]
    unfold Y U; ring
  have hsum : (∑ i ∈ V, w i ^ 2) - lin g V (fun i => w i ^ 2) A =
      (1+g) * ∑ i ∈ U, w i ^ 2 := by
    rw [lin,← sum_sub_distrib,show U = V.filter (fun i => i ∉ A) by ext; simp [U],
      sum_filter,mul_sum]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [zeta,hi]; ring
  rw [h,hsum,bern_add,bern_sub,bern_mul,bern_mul,bern_const]
  unfold Y
  rw [lin_mean he,lin_second he]
  have hq := sub_pos.mpr hg
  field_simp
  ring

theorem lin_pair (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (V : Edge) (w : ℕ → ℝ) (J : Edge → ℝ) :
    pair z V (lin g V w) J = g * ∑ i ∈ V, w i * Cube.slope z V J i := by
  rw [lin_integrate hz hz' he,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold Cube.slope
  linear_combination -(w i*bern z (V.erase i) (diff i J))*he

theorem response_pair (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (V : Edge) (f J : Edge → ℝ) :
    pair z V f (response g V J) = -(pair z V J (disjointAvg g V f))/g := by
  rw [← self_adjoint hz hz' he V f J, pair,pair]
  rw [neg_div,div_eq_inv_mul, ← neg_mul, ← bern_mul]
  apply bern_congr
  intro A _
  unfold response
  ring

theorem scaled_linear_pair (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 < g) (hu : g < 1) (V : Edge) (w : ℕ → ℝ) (J : Edge → ℝ) :
    pair z V (lin g V w) (response g V J) = pair z V (lin g V w) J := by
  rw [response_pair hz hz' he,pair_comm z V (lin g V w) J]
  simp only [pair,conditional_lin hu]
  have hp : bern z V (fun E => J E * (-g * lin g V w E)) =
      -g * bern z V (fun E => J E * lin g V w E) := by
    rw [← bern_mul]; exact bern_congr fun _ _ => by ring
  rw [hp]; field_simp

theorem response_sq_pair (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 < g) (hu : g < 1) (V : Edge) (w : ℕ → ℝ) (J : Edge → ℝ) :
    pair z V (fun A => lin g V w A ^ 2) (response g V J) +
      g*pair z V (fun A => lin g V w A ^ 2) J =
      (1-g^2)*(g*∑ i ∈ V, (w i)^2 * Cube.slope z V J i) -
      (1-g^2)*bern z V J*(∑ i ∈ V, (w i)^2) := by
  let sqw := fun i => w i ^ 2
  let W := lin g V w
  have hm : pair z V J (disjointAvg g V (fun A => W A ^ 2)) =
      g^2*pair z V (fun A => W A ^ 2) J +
      g*(1-g^2)*((∑ i ∈ V, w i ^ 2)*bern z V J - pair z V (lin g V sqw) J) := by
    unfold W pair
    rw [← bern_mul,← bern_mul,← bern_sub,← bern_mul,← bern_add]
    apply bern_congr
    intro A _
    rw [conditional_sq hu]
    unfold sqw
    ring
  rw [response_pair hz hz' he,hm,lin_pair hz hz' he]
  unfold W sqw
  field_simp
  ring

end
end FixT.Cube
