module

public import Common.Families
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Uniform averages and the adjoint pair of disjoint-sampling operators. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {A B : Family} {Q : Edge} {r s : ℕ} {f g : Edge → ℝ}

def av (A : Family) (f : Edge → ℝ) : ℝ := (∑ E ∈ A, f E) / #A

def mass (A B : Family) : ℝ := (#(A ∩ B) : ℝ) / #A

def sqMean (A : Family) (f : Edge → ℝ) := av A fun E => (f E) ^ 2

theorem av_const (hA : A.Nonempty) (a : ℝ) : av A (fun _ => a) = a := by
  have hp : (0 : ℝ) < #A := Nat.cast_pos.mpr (card_pos.mpr hA)
  simp [av, mul_div_cancel_left₀ _ hp.ne']

theorem av_mono (h : ∀ E ∈ A, f E ≤ g E) : av A f ≤ av A g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem av_congr (h : ∀ E ∈ A, f E = g E) : av A f = av A g := by
  unfold av
  rw [sum_congr rfl h]

theorem av_add (A : Family) (f g : Edge → ℝ) :
    av A (fun E => f E + g E) = av A f + av A g := by
  rw [av, av, av, sum_add_distrib, add_div]

theorem av_sub (A : Family) (f g : Edge → ℝ) :
    av A (fun E => f E - g E) = av A f - av A g := by
  rw [av, av, av, sum_sub_distrib, sub_div]

theorem av_smul (A : Family) (a : ℝ) (f : Edge → ℝ) :
    av A (fun E => a * f E) = a * av A f := by
  rw [av, av, ← mul_sum, mul_div_assoc]

theorem av_indicator (A B : Family) :
    av A (fun E => if E ∈ B then 1 else 0) = mass A B := by
  rw [av, mass, sum_boole, filter_mem_eq_inter]

theorem slice_nonempty (h : r ≤ #Q) : (Q.powersetCard r).Nonempty :=
  card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos h)

theorem complement_size {E : Edge} (he : E ∈ Q.powersetCard r) :
    #(Q \ E) = #Q - r := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
  rw [card_sdiff_of_subset hs, hc]

/-- Conditional mean over s-sets disjoint from E, multiplied by d. -/
def kernel (Q : Edge) (s : ℕ) (d : ℝ) (f : Edge → ℝ) (E : Edge) : ℝ :=
  d * av ((Q \ E).powersetCard s) f

private theorem disjoint_denominator (m r s : ℕ) :
    m.choose r * (m - r).choose s = m.choose s * (m - s).choose r := by
  have h₁ := Nat.choose_mul (n := m) (Nat.le_add_right r s)
  have h₂ := Nat.choose_mul (n := m) (Nat.le_add_left s r)
  rw [Nat.add_sub_cancel_left] at h₁
  rw [Nat.add_sub_cancel] at h₂
  rw [← h₁, ← h₂, Nat.choose_symm_of_eq_add (show r + s = r + s from rfl)]

private theorem powersetCard_complement {E : Edge} :
    (Q \ E).powersetCard s = (Q.powersetCard s).filter (fun D => Disjoint E D) := by
  ext D
  simp only [mem_powersetCard, mem_filter]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨⟨hs.trans (sdiff_subset ..), hc⟩,
      disjoint_right.mpr (fun _ h => (mem_sdiff.mp (hs h)).2)⟩
  · rintro ⟨⟨hs, hc⟩, hd⟩
    exact ⟨fun _ h => mem_sdiff.mpr ⟨hs h, disjoint_right.mp hd h⟩, hc⟩

private theorem kernel_expand (Q : Edge) (r s : ℕ) (d : ℝ) (f g : Edge → ℝ) :
    av (Q.powersetCard r) (fun E => g E * kernel Q s d f E) =
      d * (∑ E ∈ Q.powersetCard r, ∑ D ∈ Q.powersetCard s,
        if Disjoint E D then g E * f D else 0) /
      ((#Q).choose r * (#Q - r).choose s : ℕ) := by
  unfold av kernel
  rw [card_powersetCard, Nat.cast_mul]
  rw [div_mul_eq_div_div_swap, mul_sum]
  conv_rhs => lhs; rw [div_eq_mul_inv, sum_mul]
  congr 1
  apply sum_congr rfl
  intro E he
  dsimp only
  rw [av, card_powersetCard, complement_size he, powersetCard_complement, ← sum_filter, ← mul_sum]
  ring

theorem kernel_adjoint (Q : Edge) (r s : ℕ) (d : ℝ) (f g : Edge → ℝ) :
    av (Q.powersetCard r) (fun E => g E * kernel Q s d f E) =
      av (Q.powersetCard s) (fun D => f D * kernel Q r d g D) := by
  rw [kernel_expand, kernel_expand, disjoint_denominator, sum_comm]
  congr 2
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro E _
  simp only [mul_comm, disjoint_comm]

theorem kernel_mean (hrs : r + s ≤ #Q) (d : ℝ) (f : Edge → ℝ) :
    av (Q.powersetCard r) (kernel Q s d f) = d * av (Q.powersetCard s) f := by
  have h := kernel_adjoint Q r s d f (fun _ => 1)
  simp only [one_mul] at h
  rw [h, ← av_smul]
  apply av_congr
  intro D hd
  have hr : r ≤ #(Q \ D) := by rw [complement_size hd]; omega
  rw [kernel, av_const (slice_nonempty hr), mul_one, mul_comm]

end

end LargeKT
