module

public import FixT.Parameters
public import LargeKT.CountLaw

/-! A three-valued table is encoded by its two nested upper level sets.
The finite product measure is the sum of its atom weights. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

def prob (t : ℕ) (V : Edge) (P : Edge → Prop) :=
  bern (p t) V fun A => flag (P A)

variable {V : Edge} {t n d : ℕ} {P Q : Edge → Prop}

theorem prob_mono (ht : 3 ≤ t) (h : ∀ A ⊆ V, P A → Q A) : prob t V P ≤ prob t V Q := by
  obtain ⟨h₁,h₂,h₃⟩ := probs ht
  refine bern_le h₁.le (by linarith) fun A ha => ?_
  by_cases hP : P A
  · rw [flag_of _ hP, flag_of _ (h A ha hP)]
  · rw [flag_not _ hP]
    exact flag_nonneg _

theorem prob_bounds (ht : 3 ≤ t) (V : Edge) (P : Edge → Prop) :
    0 ≤ prob t V P ∧ prob t V P ≤ 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := probs ht
  have h₄ : p t ≤ 1 := by linarith
  constructor
  · exact (bern_const (p t) V 0).ge.trans (bern_le h₁.le h₄ fun _ _ => flag_nonneg _)
  · exact (bern_le h₁.le h₄ fun _ _ => flag_le_one _).trans_eq (bern_one ..)

structure Table where
  B : Edge → Prop
  K : Edge → Prop

def PrefersLeft (V : Edge) (P : Edge → Prop) : Prop :=
  ∀ A ⊆ V, ∀ i ∈ V, ∀ j ∈ V, i < j → P (insert j A) → i ∉ A → j ∉ A → P (insert i A)

def IncreasingOn (V H : Edge) (P : Edge → Prop) : Prop :=
  ∀ A ⊆ V, ∀ i ∈ H, P A → P (insert i A)

namespace Table
variable (T : Table)

/-- Including empty rows and repetitions. Summing row lengths avoids a union
in the expression for the number of uncovered coordinates. -/
def Legal (V : Edge) (t : ℕ) : Prop :=
  ∀ A : Fin t → Edge, (∀ i, A i ⊆ V) → Pairwise (fun i j => Disjoint (A i) (A j)) →
    (∀ i, T.B (A i)) → ∀ I : Finset (Fin t), (∀ i ∈ I, T.K (A i)) →
      (∑ i, #(A i)) + #I ≤ #V

/-- The hypotheses needed at the interface with the uniform layer. -/
structure Ordered (t N : ℕ) : Prop where
  nested : ∀ A ⊆ range N, T.K A → T.B A
  extend : ∀ A ⊆ range N, ∀ i ∈ range N, T.K A → T.B (insert i A)
  legal : T.Legal (range N) t
  leftB : PrefersLeft (range N) T.B
  leftK : PrefersLeft (range N) T.K
  incB : IncreasingOn (range N) (range (t-1)) T.B
  incK : IncreasingOn (range N) (range (t-1)) T.K

def high (t N : ℕ) := prob t (range N) T.K
def positive (t N : ℕ) := prob t (range N) T.B
def middle (t N : ℕ) := T.positive t N - T.high t N
def score (t N : ℕ) := T.high t N + x t * T.middle t N
def avoid (t N : ℕ) := prob t (range N) fun A => T.B A ∧ Disjoint A (range (t-1))
def charge (t N d : ℕ) := T.high t N + q t ^ d * T.middle t N

theorem levels {N : ℕ} (ht : 3 ≤ t) (h : T.Ordered t N) :
    0 ≤ T.high t N ∧ 0 ≤ T.middle t N ∧ T.high t N + T.middle t N ≤ 1 := by
  unfold middle
  rw [add_sub_cancel]
  exact ⟨(prob_bounds ht _ _).1, sub_nonneg.mpr (prob_mono ht h.nested),
    (prob_bounds ht _ _).2⟩

end Table

/-- The only stability case needed in the star phase is a vanishing middle level. -/
structure Extension (t : ℕ) : Prop where
  bound : ∀ N, t-1 ≤ N → ∀ T : Table, T.Ordered t N → T.score t N ≤ x t
  stable : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ N, t-1 ≤ N → ∀ T : Table,
    T.Ordered t N → x t - δ ≤ T.score t N → T.middle t N ≤ δ → T.avoid t N ≤ ε

/-- A uniform gap on the clique side controls all high rows. -/
theorem Extension.clique (he : Extension t) (ht : 3 ≤ t) (h : x t < q t ^ d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N, t-1 ≤ N → ∀ T : Table, T.Ordered t N →
      q t ^ d - δ ≤ T.charge t N d → T.high t N ≤ ε := by
  refine ⟨(q t ^ d - x t)*ε, mul_pos (sub_pos.mpr h) hε, ?_⟩
  intro N hN T hT hnear
  have hs := he.bound N hN T hT
  have hm := (T.levels ht hT).2.2
  unfold Table.score at hs
  unfold Table.charge at hnear
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
  linarith only [hs, hnear, mul_le_mul_of_nonneg_left hm (sub_pos.mpr h).le]

theorem Extension.star (he : Extension t) (ht : 3 ≤ t) (h : q t ^ d < x t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N, t-1 ≤ N → ∀ T : Table, T.Ordered t N →
      x t - δ ≤ T.charge t N d → T.avoid t N ≤ ε := by
  obtain ⟨δ,hδ,hst⟩ := he.stable ε hε
  refine ⟨min δ ((x t-q t ^ d)*δ), lt_min hδ (mul_pos (sub_pos.mpr h) hδ), ?_⟩
  intro N hN T hT hnear
  have hs := he.bound N hN T hT
  have hm := (T.levels ht hT).2.1
  unfold Table.score at hs
  unfold Table.charge at hnear
  apply hst N hN T hT
  · unfold Table.score
    linarith only [hnear, min_le_left δ ((x t - q t^d)*δ), mul_le_mul_of_nonneg_right h.le hm]
  · apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
    linarith only [hs, hnear, min_le_right δ ((x t - q t^d)*δ)]

end
end FixT
