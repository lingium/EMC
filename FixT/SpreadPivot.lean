module

public import FixT.SpreadSection

/-! A one-coordinate test for the conditional variance. The tangent is
evaluated at a fixed real number, independently of the dimension. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Spread
noncomputable section
variable {s i : ℕ} {V H : Edge} {T : Table}

def pivotMean (s : ℕ) (T : Table) (V H : Edge) (i : ℕ) :=
  bern (p (s+1)) ((V \ H).erase i) (fun A => T.F (s+1) (insert i A))

def scoreMax (s : ℕ) (a b w : ℝ) := (factor s*b-a)/p s + w + (factor s-1)*b

private theorem response_slope {z g : ℝ} (hz : 0 < z) (hz' : z < 1) (he : g*(1-z)=z)
    (hg : 0 < g) (hi : i ∈ V) (f : Edge → ℝ) :
    Cube.slope z V (Cube.response g V f) i = Cube.slope z V f i := by
  unfold Cube.slope
  have h₁ := coeff_response hz hz' he (singleton_subset_iff.mpr hi) f
  rw [Cube.factor,card_singleton,pow_one,div_self (neg_ne_zero.mpr hg.ne'),one_mul,
    Cube.singleton hz hz' hi,Cube.singleton hz hz' hi] at h₁
  rw [mul_left_cancel₀ (sd_pos hz hz').ne' h₁]

theorem pivot_means (hs : 10 ≤ s) (hH : H ⊆ V) (hh : #H = s)
    (hinc : ∀ j ∈ H, T.Up V j) (hi : i ∈ V \ H) :
    let a := alpha s T V H
    let b := beta s T V H
    let w := W s T V i
    w+a-b ≤ pivotMean s T V H i ∧ pivotMean s T V H i ≤ 1 ∧
      bern (p (s+1)) ((V \ H).erase i) (fun A => response s T V H (insert i A)) ≤
        scoreMax s a b w := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs'
  let z := p (s+1)
  let D := V \ H
  let j := tail T s H
  let a := alpha s T V H
  let b := beta s T V H
  have h₀ : 0 ≤ bern z (D.erase i) (fun A => j (insert i A)) := by
    refine (bern_const z (D.erase i) 0).ge.trans (bern_le hz.le hz'.le fun A ha => ?_)
    exact (tail_bounds hs' hH hh hinc (insert_subset hi (ha.trans (erase_subset ..)))).1
  rw [Table.section_mean (show i ∈ D from hi)] at h₀
  have hsub : 0 ≤ b + Cube.slope z D j i := h₀
  have h₁ := slope_signal hs' hH hh T hi
  rw [slope_split,one_mul] at h₁
  have hmean : bern z D (response s T V H) = (factor s*b-a)/p s := by
    rw [response,response_mean hz hz' he,show signal s T H (factor s) = (fun A => T.F (s+1) A - factor s * tail T s H A) by rfl,bern_sub,bern_mul,neg_sub];rfl
  have hrate : 0 ≤ factor s - 1 := sub_nonneg.mpr (factor_bounds hs).1
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [pivotMean,Table.section_mean hi]
    unfold W alpha beta
    unfold b beta z D j at hsub
    linarith only [h₁,hsub]
  · exact (bern_le hz.le hz'.le (fun A _ => (T.F_bounds (by omega : 3 ≤ s+1)
      (insert i A)).2)).trans_eq (bern_one ..)
  · rw [Table.section_mean hi,show bern (p (s+1)) (V \ H) _ = _ from hmean,response,
      response_slope hz hz' he hg hi,slope_split,scoreMax]
    unfold W b beta z D j a alpha at *
    linarith only [h₁,mul_nonneg hrate hsub]

private theorem pivot_test {z q u m : ℝ} {f Z : Edge → ℝ}
    (hz : 0 < z) (hz' : z < 1) (hq : 0 ≤ q) (θ : ℝ)
    (hf : ∀ A ⊆ V, 0 ≤ f A ∧ f A ≤ 1)
    (hu : ∀ A ⊆ V, 0 < f A → u ≤ Z A) (hm : bern z V Z ≤ m) :
    (6/5*q*(u-m) - 9/25*(1-2*θ))*bern z V f-9/25*θ^2 ≤
      q^2*Cube.variance z V Z := by
  let μ := bern z V Z
  have hpt (A : Edge) (ha : A ⊆ V) :
      (6/5*q*(u-μ)-9/25*(1-2*θ))*f A ≤
        q^2*(Z A*Z A) + (6/5*q*θ - 2*q^2*μ)*Z A +
          (q^2*μ^2-6/5*q*θ*μ+9/25*θ^2) := by
    obtain ⟨hl,hr⟩ := hf A ha
    have hh : u*f A ≤ Z A*f A := by
      rcases hl.eq_or_lt with h|h
      · rw [← h,mul_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right (hu A ha h) hl
    linarith only [mul_le_mul_of_nonneg_left hh hq,mul_le_mul_of_nonneg_left hr hl,
      sq_nonneg (q*(Z A-μ)-3/5*(f A-θ))]
  have hh := bern_le hz.le hz'.le hpt
  rw [bern_mul,bern_add,bern_add,bern_mul,bern_mul,bern_const] at hh
  have hp : 0 ≤ bern z V f := (bern_const z V 0).ge.trans
    (bern_le hz.le hz'.le fun A ha => (hf A ha).1)
  unfold μ at hh
  rw [Cube.variance,pair]
  linarith only [hh,mul_le_mul_of_nonneg_right hm (mul_nonneg hq hp)]

theorem pivot_variance (hs : 10 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hH : H ⊆ V) (hh : #H = s) (hinc : ∀ j ∈ H, T.Up V j) (hi : i ∈ V \ H) (θ : ℝ) :
    let a := alpha s T V H
    let b := beta s T V H
    let w := W s T V i
    (6/5*q (s+1)*(level s-scoreMax s a b w)-9/25*(1-2*θ))*pivotMean s T V H i-9/25*θ^2 ≤
      factor s^2*(tau s T V H-p s*w^2) + p s^2*q (s+1)*(a+factor s^2*odds (s+1)*b) := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨hz,hz',_⟩ := conditional_bias hs'
  have h₁ := (pivot_means hs hH hh hinc hi).2.2
  have h₂ := pivot_test hz hz' (probs (by omega : 3 ≤ s+1)).2.1.le θ
    (fun A _ => T.F_bounds (by omega : 3 ≤ s+1) (insert i A))
    (fun A ha => high_on_positive hs' hu h hH hh hinc (insert_subset hi
      (ha.trans (erase_subset ..)))) h₁
  exact h₂.trans (section_var hs h hH hh hinc hi)

end
end FixT.Spread
