module

public import FixT.Moments

/-! Integration by parts against the conditional score. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT.Cube
noncomputable section
variable {g z : ℝ} {V : Edge} {i : ℕ}

theorem disjoint_linear (g : ℝ) (V : Edge) (f h : Edge → ℝ) (A : Edge) :
    disjointAvg g V (fun X => f X - h X) A =
      disjointAvg g V f A - disjointAvg g V h A := bern_sub ..

theorem at_one (hi : i ∉ V) (A : Edge) (f : Edge → ℝ) (g : ℝ) :
    response g (insert i V) f (insert i A) = -disjointAvg g V f A / g := by
  have heq : insert i V \ insert i A = V \ A := by ext; simp; grind
  rw [response,disjointAvg,heq,disjointAvg]

theorem response_diff (hg : 0 < g) (hi : i ∉ V) {A : Edge} (ha : A ⊆ V) (f : Edge → ℝ) :
    diff i (response g (insert i V) f) A = disjointAvg g V (diff i f) A := by
  have hi' := notMem_mono ha hi
  have heq : insert i V \ A = insert i (V \ A) := by ext; simp; grind
  rw [diff,at_one hi,response,disjointAvg,disjointAvg,disjointAvg,
    heq,bern_insert (notMem_mono (sdiff_subset ..) hi),bern_add,bern_mul,bern_mul]
  unfold diff
  rw [bern_sub]
  field_simp
  ring

theorem section_pair (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z) (hg : 0 < g)
    (hi : i ∉ V) (f : Edge → ℝ) :
    bern z V (diff i (fun A => f A * response g (insert i V) f A)) =
      (1-g) * pair z V (diff i f) (fun A => response g (insert i V) f (insert i A)) := by
  let Z := fun A => response g (insert i V) f (insert i A)
  have h₁ : bern z V (diff i (fun A => f A * response g (insert i V) f A)) =
      pair z V (diff i f) Z + pair z V f (disjointAvg g V (diff i f)) := by
    rw [pair,pair,← bern_add]
    apply bern_congr
    intro A ha
    rw [← response_diff hg hi ha]
    unfold Z diff
    ring
  have h₂ : pair z V f (disjointAvg g V (diff i f)) = -g * pair z V (diff i f) Z := by
    rw [self_adjoint hz hz' he,pair,pair,← bern_mul]
    apply bern_congr
    intro A _
    unfold Z
    rw [at_one hi]
    field_simp
  rw [h₁,h₂,sub_mul,one_mul]; ring

theorem gradient_formula (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z) (hg : 0 < g)
    (V : Edge) (w : ℕ → ℝ) (f : Edge → ℝ) :
    pair z V (lin g V w) (fun A => f A * response g V f A) =
      (1-g)*z * ∑ i ∈ V, w i * pair z (V.erase i) (diff i f)
        (fun A => response g V f (insert i A)) := by
  rw [lin_integrate hz hz' he,mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := section_pair hz hz' he hg (notMem_erase i V) f
  rw [insert_erase hi] at h
  rw [h]
  ring

theorem eigen_range (hg : 0 ≤ g) (hg' : g ≤ 1) (d : ℕ) (hd : 1 ≤ d) :
    -g ≤ (-g)^d ∧ (-g)^d ≤ g^2 := by
  induction d,hd using Nat.le_induction with
  | base => rw [pow_one]; exact ⟨le_rfl,(neg_nonpos.mpr hg).trans (sq_nonneg _)⟩
  | succ d _ ih =>
    rw [pow_succ]
    have h := ih.2.trans (pow_le_one₀ hg hg')
    constructor <;> nlinarith [ih.1]

def gapForm (z g : ℝ) (V : Edge) (f h : Edge → ℝ) :=
  (1-g^2)*bern z V f*bern z V h + g^2*pair z V f h - pair z V f (disjointAvg g V h)

theorem gap_sum (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (V : Edge) (f h : Edge → ℝ) :
    gapForm z g V f h = ∑ S ∈ V.powerset.erase ∅,
      (g^2-(-g)^#S)*coeff z V f S*coeff z V h S := by
  have hh : disjointAvg g V h = noise z (-g) V h := funext (disjoint_noise hz hz' he V h)
  rw [gapForm,hh,noise_expansion,parseval hz hz',
    ← add_sum_erase _ (fun S => coeff z V f S * coeff z V h S) (mem_powerset.mpr (empty_subset V)),
    coeff_empty,coeff_empty]
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  ring

theorem gap_square (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (V : Edge) (f h : Edge → ℝ) (a : ℝ) :
    4*a*(gapForm z g V f h - a * gapForm z g V h h) ≤ g*(1+g)*variance z V f := by
  rw [gap_sum hz hz' he,gap_sum hz hz' he,variance_expansion hz hz',
    mul_sum,← sum_sub_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro S hs
  obtain ⟨hl,hu⟩ := eigen_range hg hg' #S (card_pos.mpr (nonempty_iff_ne_empty.mpr
    (mem_erase.mp hs).1))
  linarith only [mul_nonneg (sub_nonneg.mpr hu)
    (sq_nonneg (coeff z V f S - 2*a*coeff z V h S)),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (coeff z V f S))]

end
end FixT.Cube
