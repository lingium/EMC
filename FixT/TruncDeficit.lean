module

public import FixT.TruncLoss

/-! Completing a quadratic majorant to estimate the loss of a positive point. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc
noncomputable section

def tangentCost (t h : ℝ) := (1-t)^2/(4*h)
def fourthFactor (g : ℝ) := max (1-4*g+g^2) 0

def degreeCost (t h z v : ℝ) := z*(2*tangentCost t h + z + 2*t*v)
def deficitLower (t h z g b x v m : ℝ) :=
  (2*z*b-t^2-(3*h^2-2*h*t+t^2)*v)*v +
    m*(z^2*b*x*g - (2*t*h*(1-g)+h^2*fourthFactor g/4)*v)

variable {g p₀ z h m : ℝ} {V : Edge} {w : Weights}

theorem deficit_point (hh : 0 < h) (hz : 0 ≤ z) {f : ℝ} (hf : 0 ≤ f) (t v X : ℝ) :
    2*z*(X*f) ≤ 2*z*(tangentCost t h+t*v)*f + z^2*f^2 +
      (t^2*X^2+2*t*h*X^3+h^2*X^4 + t^2*v^2 - 2*t^2*v*X - 2*h*t*v*X^2) := by
  have h₁ : X ≤ tangentCost t h + t*X + h*X^2 := by
    rw [tangentCost]
    field_simp
    linarith only [sq_nonneg (2*h*X-(1-t))]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*z*f by positivity),
    sq_nonneg (z*f-(t*X+h*X^2-t*v))]

theorem fourth_ctrl (he : g*(1-p₀) = p₀) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hw : ∀ i ∈ V, 0 ≤ w i ∧ w i ≤ m) (hm : m ≤ 1/4) :
    let v := variance g V w
    bern p₀ V (fun A => lin g V w A ^ 3) ≤ (1-g)*m*v ∧
    bern p₀ V (fun A => lin g V w A ^ 4) ≤ 3*v^2 + fourthFactor g*m*v/4 := by
  have h₁ : ∑ i ∈ V, w i ^ 3 ≤ m * ∑ i ∈ V, w i^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right (hw i hi).2 (sq_nonneg _)
  have h₂ : ∑ i ∈ V, w i ^ 4 ≤ m/4 * ∑ i ∈ V, w i^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := hw i hi
    have ht : w i^2 ≤ m/4 := by nlinarith [hi'.1,hi'.2]
    exact (by rw [show w i^4 = w i^2*w i^2 by ring]; exact mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  dsimp only
  rw [lin_third he,lin_fourth he,variance]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sub_nonneg.mpr hg') hg)]
  have hh : 0 ≤ fourthFactor g := le_max_right ..
  have h₃ : 1-4*g+g^2 ≤ fourthFactor g := le_max_left ..
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hg hh),
    mul_le_mul_of_nonneg_right h₃ (mul_nonneg hg (sum_nonneg (s := V) (f := fun i => w i^4)
      (fun _ _ => by positivity)))]

theorem loss_majorant (hp : 0 ≤ p₀) (hp' : p₀ ≤ 1) (he : g*(1-p₀) = p₀)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hw : ∀ i ∈ V, 0 ≤ w i ∧ w i ≤ m) (hm : m ≤ 1/4)
    {F : Edge → ℝ} (hf : ∀ A ⊆ V, 0 ≤ F A)
    {t : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hz : 0 ≤ z) :
    let X := lin g V w
    let v := variance g V w
    2*z*pair p₀ V X F ≤ 2*z*(tangentCost t h+t*v)*bern p₀ V F +
      z^2*bern p₀ V (fun A => F A^2) + t^2*v + (3*h^2-2*h*t+t^2)*v^2 +
        (2*t*h*(1-g)+h^2*fourthFactor g/4)*m*v := by
  let X := lin g V w
  let v := variance g V w
  have hs := bern_le hp hp' fun A ha => deficit_point hh hz (hf A ha) t v (X A)
  simp only [bern_add,bern_sub,bern_mul,bern_const] at hs
  have h₀ : bern p₀ V X = 0 := lin_mean he _ _
  have h₂ : bern p₀ V (fun A => X A^2) = v := lin_second he _ _
  have h₃ : bern p₀ V (fun A => X A^3) ≤ (1-g)*m*v := (fourth_ctrl he hg hg' hw hm).1
  have h₄ : bern p₀ V (fun A => X A^4) ≤ 3*v^2+fourthFactor g*m*v/4 :=
    (fourth_ctrl he hg hg' hw hm).2
  rw [h₀,h₂] at hs
  dsimp only
  unfold X v at *
  rw [pair]
  linarith only [hs,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*t*h by positivity),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg h)]

variable {s i : ℕ} {T : Table} {r ε t : ℝ}

theorem finite_deficit (hs : 3 ≤ s) (hu : Upper s) (H : Standard (s+1) V T)
    (hi : i ∈ V) (hup : T.Up V i) (hC : odds s ≤ odds (s+1)) (hA : p s*odds (s+1) ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (herr : ∑ j ∈ V.erase i, error s V T i j ^ 2 ≤ ε^2) (hε : 0 ≤ ε)
    (hmax : m = 0 ∨ ∃ j ∈ V, m = fall s V T j) (hm : m ≤ 1/4)
    (hcoord : ∀ j ∈ V, fall s V T j ≤ m) (ht : 0 ≤ t) (hh : 0 < h) (hz : 0 ≤ z) :
    let v := relEnergy s V T r
    let g := p s
    let b := baseMass s
    deficitLower t h z g b (x (s+1)) v m ≤
      degreeCost t h z v*lossMean s V T i +
        (2*z*b*Real.sqrt (g*v) + z^2*b*x (s+1)*g)*ε := by
  let W := V.erase i
  let X := direction s V T r
  let F := defect s (restrict T i)
  let a := prob (s+1) W (restrict T i).middleRow
  obtain ⟨hp,hp',he,hg,hg'⟩ := conditional_bias hs
  have hb := (LogComparison.group_pos hs).2
  have ht' : 3 ≤ s+1 := by omega
  have hx : 0 < x (s+1) := by linarith only [(phase_bounds ht').1]
  have hf := up_zero hs hu H hi hup
  have hY (j) (hj : j ∈ W) : 0 ≤ X j ∧ X j ≤ m := by
    have hn := fall_nonneg s V T j
    exact ⟨mul_nonneg hr hn,(mul_le_of_le_one_left hn hr').trans
      (hcoord j (mem_erase.mp hj).2)⟩
  have hM : p s*(m-ε) ≤ a := by
    by_cases hm₀ : m = 0
    · rw [hm₀]
      exact (mul_nonpos_of_nonneg_of_nonpos hg.le (by linarith)).trans (prob_bounds ht' _ _).1
    obtain ⟨j,hj,hmj⟩ := hmax.resolve_left hm₀
    have hn : i ≠ j := by rintro rfl; exact hm₀ (hmj.trans hf)
    have hd := (H.unate j hj).resolve_left (fun hu' => hm₀ (hmj.trans (up_zero hs hu H hj hu')))
    have hsq := (single_le_sum (f := fun j => (error s V T i j)^2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨hn.symm,hj⟩)).trans herr
    have hle := (le_abs_self (error s V T i j)).trans ((sq_le_sq.mp hsq).trans_eq
      (abs_of_nonneg hε))
    rw [hmj]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) hg.le).trans
      (section_middle hs hi hj hn hd H.extend hC hA)
  have hF : ∀ A ⊆ W, 0 ≤ F A := fun _ ha => (defect_values hs (restrict_nested hi H.nested) ha).1
  have h₁ := loss_linear hs hu H hi hC hr hr' hf herr hε
  have h₂ := loss_majorant hp.le hp'.le he hg.le hg' hY hm hF ht hh hz
  dsimp only at h₁ h₂ ⊢
  unfold F W X at *
  rw [direction_energy hf hi,loss_second hs hi H.nested] at h₂
  unfold a at hM
  unfold deficitLower degreeCost lossMean at *
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*z),
    mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ z^2*baseMass s*x (s+1))]

end
end FixT.Trunc
