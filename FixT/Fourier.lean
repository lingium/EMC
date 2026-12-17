module

public import FixT.Table
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Biased Fourier analysis on a finite set of labels. All expectations are finite sums. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge
namespace FixT.Cube
noncomputable section
variable {z : ℝ} {i : ℕ} {V S A : Edge} {f g : Edge → ℝ}

def sd (z : ℝ) := Real.sqrt (z * (1-z))
def bit (z : ℝ) (i : ℕ) (A : Edge) := ((if i ∈ A then 1 else 0) - z) / sd z
def chi (z : ℝ) (S A : Edge) := ∏ i ∈ S, bit z i A
def coeff (z : ℝ) (V : Edge) (f : Edge → ℝ) (S : Edge) :=
  bern z V fun A => f A * chi z S A
def diff (i : ℕ) (f : Edge → ℝ) (A : Edge) := f (insert i A) - f A
def pair (z : ℝ) (V : Edge) (f g : Edge → ℝ) := bern z V fun A => f A * g A

theorem sd_pos (hz : 0 < z) (hz' : z < 1) : 0 < sd z :=
  Real.sqrt_pos.mpr (mul_pos hz (sub_pos.mpr hz'))

theorem sd_sq (hz : 0 < z) (hz' : z < 1) : sd z ^ 2 = z*(1-z) :=
  Real.sq_sqrt (mul_nonneg hz.le (sub_nonneg.mpr hz'.le))

@[simp] theorem chi_empty (z : ℝ) (A : Edge) : chi z ∅ A = 1 := by simp [chi]
@[simp] theorem coeff_empty (z : ℝ) (V : Edge) (f : Edge → ℝ) :
    coeff z V f ∅ = bern z V f := by simp [coeff]

theorem chi_insert (hi : i ∉ S) (z : ℝ) (A : Edge) :
    chi z (insert i S) A = bit z i A * chi z S A := prod_insert hi

theorem chi_ignore (hi : i ∉ S) (z : ℝ) (A : Edge) :
    chi z S (insert i A) = chi z S A := by
  refine prod_congr rfl fun j hj => ?_
  have hj' := ne_of_mem_of_not_mem hj hi
  simp [bit,hj']

theorem coeff_add (z : ℝ) (V : Edge) (f g : Edge → ℝ) (S : Edge) :
    coeff z V (fun A => f A + g A) S = coeff z V f S + coeff z V g S := by
  simp only [coeff,add_mul,bern_add]

theorem coeff_sub (z : ℝ) (V : Edge) (f g : Edge → ℝ) (S : Edge) :
    coeff z V (fun A => f A - g A) S = coeff z V f S - coeff z V g S := by
  simp only [coeff,sub_mul,bern_sub]

theorem coeff_mul (z : ℝ) (V : Edge) (c : ℝ) (f : Edge → ℝ) (S : Edge) :
    coeff z V (fun A => c * f A) S = c * coeff z V f S := by
  simp only [coeff,mul_assoc,bern_mul]

theorem coeff_skip (hi : i ∉ V) (hs : S ⊆ V) (z : ℝ) (f : Edge → ℝ) :
    coeff z (insert i V) f S =
      (1-z)*coeff z V f S + z*coeff z V (fun A => f (insert i A)) S := by
  unfold coeff
  rw [bern_insert hi, bern_add, bern_mul, bern_mul]
  simp only [chi_ignore (notMem_mono hs hi)]

theorem coeff_insert (hz : 0 < z) (hz' : z < 1) (hi : i ∉ V) (hs : S ⊆ V)
    (f : Edge → ℝ) :
    coeff z (insert i V) f (insert i S) = sd z * coeff z V (diff i f) S := by
  have hsi := notMem_mono hs hi
  have hd := sd_pos hz hz'
  rw [coeff, coeff, bern_insert hi, ← bern_mul]
  apply bern_congr
  intro A ha
  have hai := notMem_mono ha hi
  simp only [chi_insert hsi, chi_ignore hsi, bit, ite_eq_right hai, mem_insert_self,
    ite_true, diff]
  field_simp
  rw [sd_sq hz hz']
  ring

theorem singleton (hz : 0 < z) (hz' : z < 1) (hi : i ∈ V) (f : Edge → ℝ) :
    coeff z V f {i} = sd z * bern z (V.erase i) (diff i f) := by
  have hh := coeff_insert hz hz' (notMem_erase i V) (empty_subset _) f
  rw [insert_erase hi, coeff_empty] at hh
  exact hh

theorem reconstruction (hz : 0 < z) (hz' : z < 1) (V : Edge) (f : Edge → ℝ)
    (hA : A ⊆ V) :
    ∑ S ∈ V.powerset, coeff z V f S * chi z S A = f A := by
  induction V using Finset.induction_on generalizing f A with
  | empty =>
    have := subset_empty.mp hA
    subst A
    simp [coeff,bern,LargeKT.Bridge.weight]
  | @insert i V hi ih =>
    let Y := A.erase i
    have hy : Y ⊆ V := by
      intro j hj
      exact (mem_insert.mp (hA (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
    have hya (S : Edge) (hs : S ⊆ V) : chi z S A = chi z S Y := by
      by_cases h : i ∈ A
      · exact (congrArg (chi z S) (insert_erase h)).symm.trans (chi_ignore (notMem_mono hs hi) ..)
      · rw [show Y = A from erase_eq_of_notMem h]
    let F := if i ∈ A then (fun B => f (insert i B)) else f
    have hf : F Y = f A := by
      unfold F Y
      split
      · exact congrArg f (insert_erase ‹_›)
      · rw [erase_eq_of_notMem ‹_›]
    rw [sum_powerset_insert hi, ← sum_add_distrib, ← hf, ← ih F hy]
    apply sum_congr rfl
    intro S hs
    have hs' := mem_powerset.mp hs
    rw [coeff_skip hi hs', coeff_insert hz hz' hi hs', chi_insert (notMem_mono hs' hi),
      hya S hs']
    unfold diff
    rw [coeff_sub]
    have hd := sd_pos hz hz'
    unfold F bit
    split <;> field_simp <;> ring

theorem parseval (hz : 0 < z) (hz' : z < 1) (V : Edge) (f g : Edge → ℝ) :
    pair z V f g = ∑ S ∈ V.powerset, coeff z V f S * coeff z V g S := by
  rw [pair]
  unfold coeff
  simp_rw [← bern_mul z V (bern z V _)]
  rw [← bern_sum]
  apply bern_congr
  intro A hA
  calc
    _ = (∑ S ∈ V.powerset, coeff z V f S * chi z S A) * g A :=
      congrArg (· * g A) (reconstruction hz hz' V f hA).symm
    _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by unfold coeff; ring

end
end FixT.Cube
