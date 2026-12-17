module

public import FixT.Moments

/-!
# Product test functions for the truncated second moment

Everything is a finite Bernoulli average. Local factors may vanish. In
particular no division by 1-tᵢζᵢ is made in the marked products.
-/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc
noncomputable section

abbrev Weights := ℕ → ℝ
def variance (g : ℝ) (V : Edge) (w : Weights) := g * ∑ i ∈ V, w i ^ 2
def moment (z g : ℝ) (V : Edge) (w : Weights) (r : ℝ) :=
  bern z V fun A => (max (r-lin g V w A) 0)^2
def density (g : ℝ) (V : Edge) (t : Weights) (A : Edge) :=
  ∏ i ∈ V, (1 - t i * zeta g i A)
def marked (g : ℝ) (V : Edge) (t : Weights) (i : ℕ) (A : Edge) :=
  (zeta g i A + g*t i) * density g (V.erase i) t A
def denom (g : ℝ) (V : Edge) (t : Weights) := ∏ i ∈ V, (1 + g*(t i)^2)
def target (g : ℝ) (V : Edge) (w t : Weights) (r : ℝ) := r + g*∑ i ∈ V, w i*t i
def gain (g R : ℝ) (w t : Weights) (i : ℕ) :=
  R*t i - w i*(1+g*(t i)^2)

variable {V : Edge} {g z : ℝ} {i j : ℕ}

theorem local_product (z g : ℝ) (V : Edge) (a : ℕ → ℝ → ℝ) :
    bern z V (fun A => ∏ i ∈ V, a i (zeta g i A)) =
      ∏ i ∈ V, ((1-z)*a i (-g) + z*a i 1) := by
  induction V using Finset.induction_on with
  | empty => simp [bern_one]
  | @insert i V hi ih =>
    rw [bern_insert hi,prod_insert hi,← ih,← bern_mul]
    apply bern_congr
    intro A ha
    have he : ∏ j ∈ V, a j (zeta g j (insert i A)) = ∏ j ∈ V, a j (zeta g j A) :=
      prod_congr rfl fun _ hj => by simp [zeta,ne_of_mem_of_not_mem hj hi]
    rw [prod_insert hi,prod_insert hi,he,show zeta g i A = -g from ite_eq_right (notMem_mono ha hi),
      show zeta g i (insert i A) = 1 from ite_eq_left (mem_insert_self ..)]
    ring

theorem local_remove (hi : i ∈ V) (z g : ℝ) (b : ℝ → ℝ) (f : Edge → ℝ)
    (hf : ∀ A ⊆ V.erase i, f (insert i A) = f A) :
    bern z V (fun A => b (zeta g i A) * f A) =
      ((1-z)*b (-g) + z*b 1) * bern z (V.erase i) f := by
  conv_lhs => rw [← insert_erase hi,bern_insert (notMem_erase _ _)]
  rw [← bern_mul]
  apply bern_congr
  intro A ha
  rw [hf A ha,show zeta g i A = -g from ite_eq_right (notMem_mono ha (notMem_erase _ _)),
    show zeta g i (insert i A) = 1 from ite_eq_left (mem_insert_self ..)]
  ring

theorem density_ignore (hi : i ∉ V) (g : ℝ) (t : Weights) (A : Edge) :
    density g V t (insert i A) = density g V t A :=
  prod_congr rfl fun _ hj => by simp [zeta, ne_of_mem_of_not_mem hj hi]

theorem density_split (hi : i ∈ V) (g : ℝ) (t : Weights) (A : Edge) :
    density g V t A = (1 - t i * zeta g i A) * density g (V.erase i) t A :=
  (mul_prod_erase _ _ hi).symm

theorem density_pos (hg : 0 ≤ g) (hg' : g ≤ 1) {t : Weights}
    (ht : ∀ i ∈ V, |t i| ≤ 1) (A : Edge) : 0 ≤ density g V t A := by
  refine prod_nonneg fun i hi => sub_nonneg.mpr ?_
  have hh : |zeta g i A| ≤ 1 := by
    unfold zeta
    split
    · norm_num
    · rw [abs_neg,abs_of_nonneg hg]; exact hg'
  exact (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (ht i hi)).trans hh)

theorem density_mean (he : g*(1-z) = z) (V : Edge) (t : Weights) :
    bern z V (density g V t) = 1 := by
  unfold density
  rw [local_product z g V (fun i x => 1-t i*x)]
  exact prod_eq_one fun i _ => by linear_combination t i * he

theorem density_second (he : g*(1-z) = z) (V : Edge) (t : Weights) :
    pair z V (density g V t) (density g V t) = denom g V t := by
  unfold pair density denom
  simp only [← prod_mul_distrib]
  rw [local_product z g V (fun i x => (1-t i*x)*(1-t i*x))]
  refine prod_congr rfl fun i _ => ?_
  linear_combination (2*t i + (g-1)*(t i)^2) * he

theorem marked_mean (he : g*(1-z) = z) (hi : i ∈ V) (t : Weights) :
    bern z V (marked g V t i) = g*t i := by
  unfold marked
  rw [local_remove hi z g (fun x => x+g*t i) (density g (V.erase i) t)
    (fun A _ => density_ignore (notMem_erase _ _) g t A),density_mean he]
  linear_combination -he

theorem marked_second (he : g*(1-z) = z) (hi : i ∈ V) (t : Weights) :
    pair z V (marked g V t i) (marked g V t i) = g * denom g V t := by
  let f := density g (V.erase i) t
  have h := local_remove hi z g (fun x => (x+g*t i)^2) (fun A => f A*f A)
    (fun A _ => by unfold f; rw [density_ignore (notMem_erase _ _)])
  have heq : pair z V (marked g V t i) (marked g V t i) =
      ((1-z)*(-g+g*t i)^2+z*(1+g*t i)^2) * pair z (V.erase i) f f := by
    refine Eq.trans (bern_congr ?_) h
    intro A _
    unfold marked f
    ring
  have hl : (1-z)*(-g+g*t i)^2+z*(1+g*t i)^2 = g*(1+g*t i^2) := by
    linear_combination (g-1-2*g*t i) * he
  rw [heq,hl,show pair z (V.erase i) f f = _ from density_second he _ t,mul_assoc]
  exact congrArg (fun v => g*v) (mul_prod_erase V (fun j => 1+g*t j^2) hi)

private theorem mark_cancel (he : g*(1-z) = z) (hi : i ∈ V) (t : Weights)
    (f : Edge → ℝ) (hf : ∀ A ⊆ V.erase i, f (insert i A) = f A) :
    bern z V (fun A => ((1-t i*zeta g i A)*(zeta g i A + g*t i)) * f A) = 0 := by
  have hh : (1-z)*((1-t i*(-g))*(-g+g*t i)) + z*((1-t i*1)*(1+g*t i)) = 0 := by
    linear_combination -(1-t i)*(1+g*t i)*he
  rw [local_remove hi z g (fun x => (1-t i*x)*(x+g*t i)) f hf,hh,zero_mul]

theorem density_marked (he : g*(1-z) = z) (hi : i ∈ V) (t : Weights) :
    pair z V (density g V t) (marked g V t i) = 0 := by
  let f := fun A => density g (V.erase i) t A ^ 2
  refine Eq.trans (bern_congr ?_) (mark_cancel he hi t f (fun A _ => by
    unfold f; rw [density_ignore (notMem_erase _ _)]))
  intro A _
  rw [density_split hi]
  unfold marked f
  ring

theorem marked_orthogonal (he : g*(1-z) = z) (hi : i ∈ V) (_hj : j ∈ V)
    (hne : i ≠ j) (t : Weights) :
    pair z V (marked g V t i) (marked g V t j) = 0 := by
  let f := fun A => density g (V.erase i) t A * (zeta g j A + g*t j) *
    density g ((V.erase j).erase i) t A
  have hh (A : Edge) (_ : A ⊆ V.erase i) : f (insert i A) = f A := by
    simp only [f,density_ignore (notMem_erase _ _),zeta,mem_insert,hne.symm,false_or]
  refine Eq.trans (bern_congr ?_) (mark_cancel he hi t f hh)
  intro A _
  unfold marked f
  rw [density_split (mem_erase.mpr ⟨hne,hi⟩ : i ∈ V.erase j)]
  ring

theorem density_pair (he : g*(1-z) = z) (V : Edge) (w t : Weights) (r : ℝ) :
    pair z V (fun A => r - lin g V w A) (density g V t) = target g V w t r := by
  induction V using Finset.induction_on generalizing r with
  | empty => simp [pair,bern,target,lin,density,LargeKT.Bridge.weight]
  | @insert i V hi ih =>
    rw [pair,bern_insert hi]
    let c := g*w i*t i
    have hx : target g (insert i V) w t r = target g V w t (r+c) := by
      rw [target,target,sum_insert hi]; unfold c; ring
    rw [hx,← ih]
    apply bern_congr
    intro A ha
    obtain ⟨h₁,h₂⟩ := lin_parts hi ha w g
    have he' (D : Edge) : density g (insert i V) t D =
        (1-t i*zeta g i D)*density g V t D := prod_insert hi
    rw [h₁,h₂,he',he',density_ignore hi, show zeta g i A = -g from ite_eq_right (notMem_mono ha hi),
      show zeta g i (insert i A) = 1 from ite_eq_left (mem_insert_self ..)]
    unfold c
    linear_combination ((r-lin g V w A)*t i + w i + (g-1)*w i*t i) * density g V t A * he

theorem marked_pair (he : g*(1-z) = z) (hi : i ∈ V) (w t : Weights) (r : ℝ) :
    pair z V (fun A => r - lin g V w A) (marked g V t i) =
      g*gain g (target g V w t r) w t i := by
  let U := V.erase i
  let H := fun A => g*t i*((r - lin g U w A)*density g U t A) - g*w i*density g U t A
  have hi' : i ∉ U := notMem_erase _ _
  have he₁ : pair z V (fun A => r - lin g V w A) (marked g V t i) = bern z U H := by
    rw [pair]
    have hiV : insert i U = V := insert_erase hi
    have hrec := bern_insert hi' z (fun A => (r - lin g V w A) * marked g V t i A)
    rw [hiV] at hrec
    rw [hrec]
    apply bern_congr
    intro A ha
    obtain ⟨h₁,h₂⟩ := lin_parts hi' ha w g
    rw [hiV] at h₁ h₂
    unfold marked H U at *
    rw [h₁,h₂,density_ignore hi', show zeta g i A = -g from ite_eq_right (notMem_mono ha hi'),
      show zeta g i (insert i A) = 1 from ite_eq_left (mem_insert_self ..)]
    linear_combination (lin g (V.erase i) w A-r - (g-1)*w i + g*w i*t i) *
      density g (V.erase i) t A * he
  have he₂ : target g V w t r = target g U w t r + g*w i*t i := by
    rw [target,target,← add_sum_erase V _ hi]; unfold U; ring
  rw [he₁,he₂]
  unfold H
  rw [bern_sub,bern_mul,bern_mul,density_mean he]
  rw [show bern z U (fun A => (r - lin g U w A) * density g U t A) = _ from density_pair he U w t r]
  unfold gain
  ring

end
end FixT.Trunc
