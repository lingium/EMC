module

public import FixT.ThreeConditional
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The signed gradient correction

A finite polynomial primitive gives the factor 1/(|S|+1). Reindexing the
sum restores the marked coordinate, which gives the average over all marks
of each nonempty support.
-/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

variable {V S : Edge} {T : Table} {i : ℕ}

def cb (V : Edge) (T : Table) := coeff (p 3) V (indB T)
def ck (V : Edge) (T : Table) := coeff (p 3) V (indK T)
def cq (V : Edge) (T : Table) := proj V (indQ T)
def cp (V : Edge) (T : Table) := proj V (indP T)

private theorem primitive_nonpos (I : Family) (a : Edge → ℝ)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∑ S ∈ I, x^#S*a S ≤ 0) :
    ∑ S ∈ I, a S / (#S+1) ≤ 0 := by
  let F := fun x : ℝ => ∑ S ∈ I, x^(#S+1)*a S / (#S+1)
  have hd (x : ℝ) : HasDerivAt F (∑ S ∈ I, x^#S*a S) x := by
    apply HasDerivAt.fun_sum (A := fun S x => x^(#S+1)*a S / (#S+1))
    intro S _
    have h₁ := ((hasDerivAt_pow (#S+1) x).mul_const (a S)).div_const ((#S:ℝ)+1)
    convert h₁ using 1
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
  have hm : AntitoneOn F (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    obtain ⟨hl,hr⟩ := interior_subset hx
    rw [(hd x).deriv]
    exact h x hl hr
  have hh := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [F] using hh

private theorem noise_sign (h : Standard 3 V T) (hi : i ∈ V) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    ∑ S ∈ (V.erase i).powerset, ρ^#S *
      (coeff (p 3) (V.erase i) (gradF T i) S * coeff (p 3) (V.erase i) (gradG V T i) S) ≤ 0 := by
  obtain ⟨s,hs,hfg⟩ := signed_gradients h hi
  have hp : 0 < p 3 := by norm_num [p]
  have hq : p 3 < 1 := by norm_num [p]
  let F := fun A => s*gradF T i A
  let G := fun A => s*gradG V T i A
  have hh : pair (p 3) (V.erase i) G (noise (p 3) ρ (V.erase i) F) ≤ 0 := by
    refine le_trans ?_ (bern_const (p 3) (V.erase i) 0).le
    exact bern_le hp.le hq.le fun A ha => mul_nonpos_of_nonpos_of_nonneg
      (hfg A ha).2 (noise_nonneg hp hq hρ hρ' (fun D hd => (hfg D hd).1) A)
  rw [noise_pair] at hh
  apply le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun S _ => ?_
  unfold F G
  rw [coeff_mul,coeff_mul]
  nth_rw 1 [← one_mul (ρ^#S), ← hs]
  ring

private def cost (V : Edge) (T : Table) (i : ℕ) (S : Edge) :=
  (sd (p 3))^2 * ((coeff (p 3) (V.erase i) (gradF T i) S *
    coeff (p 3) (V.erase i) (gradG V T i) S) / (#S+1))

private theorem cost_nonpos (h : Standard 3 V T) (hi : i ∈ V) :
    ∑ S ∈ (V.erase i).powerset, cost V T i S ≤ 0 := by
  unfold cost
  rw [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (primitive_nonpos _ _ (noise_sign h hi))

theorem restore_marks (V : Edge) (f : ℕ → Edge → ℝ) :
    ∑ i ∈ V, ∑ S ∈ (V.erase i).powerset, f i S =
      ∑ S ∈ V.powerset.erase ∅, ∑ i ∈ S, f i (S.erase i) := by
  have hr (i : ℕ) (hi : i ∈ V) :
      ∑ S ∈ (V.erase i).powerset, f i S =
        ∑ S ∈ V.powerset.erase ∅, if i ∈ S then f i (S.erase i) else 0 := by
    rw [← sum_filter]
    refine sum_bij' (fun S _ => insert i S) (fun S _ => S.erase i) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨insert_ne_empty _ _, mem_powerset.mpr
        (insert_subset hi ((mem_powerset.mp hs).trans (erase_subset ..)))⟩, mem_insert_self ..⟩
    · intro S hs
      exact mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp (mem_erase.mp
        (mem_filter.mp hs).1).2))
    · exact fun _ hs => erase_insert (notMem_mono (mem_powerset.mp hs) (notMem_erase _ _))
    · exact fun _ hs => insert_erase (mem_filter.mp hs).2
    · intro S hs
      rw [erase_insert (notMem_mono (mem_powerset.mp hs) (notMem_erase _ _))]
  rw [sum_congr rfl hr,sum_comm]
  refine sum_congr rfl fun S hs => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp (mem_erase.mp hs).2)]

theorem restore_coeff (hi : i ∈ S) (hs : S ⊆ V) (f : Edge → ℝ) :
    sd (p 3) * coeff (p 3) (V.erase i) (diff i f) (S.erase i) = coeff (p 3) V f S := by
  rw [← coeff_insert (by norm_num [p]) (by norm_num [p]) (notMem_erase _ _)
    (erase_subset_erase _ hs),insert_erase hi,insert_erase (hs hi)]

private theorem cost_eq (hi : i ∈ S) (hs : S ⊆ V) (T : Table) :
    cost V T i (S.erase i) = (12*cb V T S+6*ck V T S) *
      (2*(sd (p 3)*proj (V.erase i) (markDiff i (indP T)) (S.erase i)) -
        2*ck V T S - cb V T S) / #S := by
  have hcard : (#(S.erase i) : ℝ)+1 = #S := by exact_mod_cast card_erase_add_one hi
  unfold cost gradF gradG cb ck proj
  simp only [coeff_add,coeff_sub,coeff_mul,hcard,← restore_coeff hi hs]
  ring

def gradient (V : Edge) (T : Table) (S : Edge) :=
  (12*cb V T S+6*ck V T S)*(2*(cp V T S + tag V (indP T) S) - 2*ck V T S - cb V T S)

private theorem cost_group (hs : S ∈ V.powerset.erase ∅) (T : Table) :
    ∑ i ∈ S, cost V T i (S.erase i) = gradient V T S := by
  obtain ⟨hne,hsv⟩ := mem_erase.mp hs
  have hsub := mem_powerset.mp hsv
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have hp' : (0:ℝ) < #S := Nat.cast_pos.mpr hp
  rw [sum_congr rfl (fun i hi => cost_eq hi hsub T),gradient,cp,(symP T).tag_sum hsub hp]
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp

theorem gradient_nonpos (h : Standard 3 V T) :
    ∑ S ∈ V.powerset.erase ∅, gradient V T S ≤ 0 := by
  have hs := sum_nonpos (s := V) fun _ hi => cost_nonpos h hi
  rw [restore_marks V (cost V T),sum_congr rfl (fun _ hS => cost_group hS T)] at hs
  exact hs

end
end FixT.Three
