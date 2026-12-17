module

public import FixT.ThreeNear

/-! The affine approximation on the zero level and its second-order coefficients. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

def approximation (V : Edge) (T : Table) (A : Edge) :=
  indB T A - cond V (indQ T) A - 3/4 * lin V (linB V T) A

def zeroError (V : Edge) (T : Table) (A : Edge) :=
  lin V (linB V T) A - indB T A * lin V (linB V T) A

def triple (V : Edge) (T : Table) (S : Edge) :=
  ∑ i ∈ V \ S, linB V T i * cb V T (insert i S)

variable {V S : Edge} {T : Table} {r : ℝ} {i j : ℕ}

private theorem approx_mode (hs : S ∈ V.powerset.erase ∅) (T : Table) :
    coeff (p 3) V (approximation V T) S ^ 2 ≤ 2 * modeError V T S := by
  obtain ⟨hne,hsv⟩ := mem_erase.mp hs
  have hsub := mem_powerset.mp hsv
  unfold approximation
  rw [coeff_sub,coeff_sub,coeff_mul]
  change (cb V T S - cq V T S - 3/4 * coeff (p 3) V (lin V (linB V T)) S)^2 ≤ _
  unfold modeError penalty
  by_cases h₁ : #S = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h₁
    rw [ite_eq_left h₁, coeff_lin_single (singleton_subset_iff.mp hsub)]
    unfold residual linB
    nlinarith only [sq_nonneg (ck V T {i} - cb V T {i}),
      sq_nonneg (cq V T {i} - cb V T {i}/4),sq_nonneg (cp V T {i} - 3*cb V T {i}/4)]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  rw [ite_eq_right h₁,coeff_lin_big hsub (by omega),mul_zero,sub_zero]
  split
  · unfold residual
    linarith only [sq_nonneg (ck V T S - cb V T S),sq_nonneg (cq V T S - cb V T S),
      sq_nonneg (cp V T S - 3*cb V T S)]
  · unfold sizeSq
    linarith only [sq_nonneg (cb V T S + cq V T S),sq_nonneg (ck V T S),sq_nonneg (cp V T S)]

private theorem Near.approx_empty (h : Near r V T) :
    coeff (p 3) V (approximation V T) ∅ ^ 2 ≤ 16*r^2 := by
  have hlin : coeff (p 3) V (lin V (linB V T)) ∅ = 4/9 := by
    rw [coeff_lin (empty_subset _)]
    simp
  have h₁ := abs_le.mp h.mass_bounds.1
  have h₂ := abs_le.mp h.mass_bounds.2
  unfold approximation
  rw [coeff_sub,coeff_sub,coeff_mul,hlin,coeff_empty,coeff_empty]
  change (massB V T - massQ V T - 3/4*(4/9))^2 ≤ _
  rw [show 16*r^2=(4*r)^2 by ring,sq_le_sq,abs_of_pos (by linarith [h.pos] : 0 < 4*r)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Near.zero_bound (h : Near r V T) :
    ∑ S ∈ V.powersetCard 2, coeff (p 3) V (zeroError V T) S ^ 2 ≤ 32*r^2 := by
  let f := approximation V T
  let g := zeroError V T
  have hf : pair (p 3) V f f ≤ 18*r^2 := by
    rw [parseval bias_pos bias_lt, ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset V))]
    simp only [← sq]
    have ht := sum_le_sum (s := V.powerset.erase ∅) fun S hs => approx_mode hs T
    rw [← mul_sum] at ht
    unfold f
    linarith only [ht,h.gap,h.approx_empty]
  have hg : (9/16)*pair (p 3) V g g ≤ pair (p 3) V f f := by
    rw [pair,← bern_mul,pair]
    apply bern_le bias_pos.le bias_lt.le
    intro A _
    by_cases hb : T.B A
    · have he : g A = 0 := by simp [g,zeroError,indB,flag_of _ hb]
      rw [he,mul_zero,mul_zero]
      exact mul_self_nonneg _
    have he : cond V (indQ T) A = 0 := by
      refine Eq.trans ?_ (bern_const (1/2) (V \ A) 0)
      exact bern_congr fun D _ => by simp [indQ,indB,flag_not _ hb]
    simp only [g,f,approximation,zeroError,he,indB,flag_not _ hb]
    exact le_of_eq (by ring)
  have hm : pair (p 3) V g g ≤ 32*r^2 := by linarith only [hg,hf]
  rw [parseval bias_pos bias_lt] at hm
  simp only [← sq] at hm
  exact (sum_le_sum_of_subset_of_nonneg
    (show V.powersetCard 2 ⊆ V.powerset from fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1)
    (fun _ _ _ => sq_nonneg _)).trans hm

theorem zero_pair (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j) (T : Table) :
    -coeff (p 3) V (zeroError V T) {i,j} =
      2*linB V T i * linB V T j + (4/9 + skew*(linB V T i + linB V T j)) * cb V T {i,j} +
      triple V T {i,j} := by
  have hs : ({i,j}:Edge) ⊆ V := insert_subset hi (singleton_subset_iff.mpr hj)
  have hcard : #({i,j}:Edge) = 2 := by simp [hne]
  unfold zeroError
  rw [coeff_sub,coeff_lin_big hs hcard.ge,coeff_lin_mul,zero_sub,neg_neg,
    ← sum_sdiff hs, sum_pair hne]
  have hrest (e : ℕ) (he : e ∈ V \ ({i,j}:Edge)) : e ∉ ({i,j}:Edge) := (mem_sdiff.mp he).2
  simp only [mem_insert_self,ite_true,mem_insert_of_mem (mem_singleton_self j),erase_insert
    (show i ∉ ({j}:Edge) by simp [hne]),erase_insert_of_ne hne,erase_singleton,insert_empty_eq]
  unfold triple linB cb
  rw [sum_congr (s₁ := V \ ({i,j}:Edge)) rfl (fun e he => by rw [ite_eq_right (hrest e he)])]
  ring

end
end FixT.Three
