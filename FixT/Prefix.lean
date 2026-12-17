module

public import FixT.Table
public import FixT.Critical

/-! The corrected prefixes yield a legal table directly on the clique ground. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

variable {t d k N n m : ℕ} {F : Family} {w : ℕ → ℝ} {A X E : Edge}

def count (A : Edge) (r : ℕ) := (#(A ∩ range r) : ℝ)

theorem count_insert {i : ℕ} (hi : i ∉ A) (r : ℕ) :
    count (insert i A) r = count A r + if i < r then 1 else 0 := by
  unfold count
  by_cases h : i < r
  · rw [ite_eq_left h, insert_inter_of_mem (mem_range.mpr h),
      card_insert_of_notMem (fun hc => hi (mem_inter.mp hc).1)]
    simp
  · rw [ite_eq_right h, insert_inter_of_notMem (mt mem_range.mp h), add_zero]

structure Weights (n m : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ w r
  le_one : ∀ r, w r ≤ 1
  start : ∀ r, r ≤ m → w r = 0
  finish : ∀ r, n ≤ r + m → w r = 1

def covers (w : ℕ → ℝ) (k N : ℕ) (F : Family) (a : ℕ) (A : Edge) : Prop :=
  ∃ E ∈ F, ∀ r ≤ N, count E r ≤ count A r + w r * ((k:ℝ) - #A - a)

def table (w : ℕ → ℝ) (k N : ℕ) (F : Family) : Table :=
  ⟨covers w k N F 0, covers w k N F 1⟩

theorem covers_mono (hw : Weights n m w) {a b : ℕ} (hab : a ≤ b)
    (h : covers w k N F b A) : covers w k N F a A := by
  obtain ⟨E,he,h⟩ := h
  refine ⟨E,he,fun r hr => (h r hr).trans ?_⟩
  gcongr
  exact hw.nonneg r

theorem covers_insert (hw : Weights n m w) (i : ℕ)
    (h : covers w k N F 1 A) : covers w k N F 0 (insert i A) := by
  by_cases hi : i ∈ A
  · rw [insert_eq_of_mem hi]; exact covers_mono hw (by decide) h
  obtain ⟨E,he,h⟩ := h
  refine ⟨E,he,fun r hr => (h r hr).trans ?_⟩
  rw [count_insert hi, card_insert_of_notMem hi]
  push_cast
  split <;> linarith

theorem covers_increasing (hw : Weights n m w) (hm : t-1 ≤ m) (a : ℕ) :
    IncreasingOn (range N) (range (t-1)) (covers w k N F a) := by
  intro A _ i hi ha
  by_cases hi' : i ∈ A
  · rwa [insert_eq_of_mem hi']
  obtain ⟨E,he,h⟩ := ha
  refine ⟨E,he,fun r hr => (h r hr).trans ?_⟩
  rw [count_insert hi', card_insert_of_notMem hi']
  push_cast
  split
  · linarith [hw.le_one r]
  · have := mem_range.mp hi
    rw [hw.start r (by omega)]
    simp

theorem covers_left (w : ℕ → ℝ) (k N : ℕ) (F : Family) (a : ℕ) :
    PrefersLeft (range N) (covers w k N F a) := by
  rintro A _ i _ j _ hij ⟨E,he,h⟩ hi hj
  refine ⟨E,he,fun r hr => (h r hr).trans ?_⟩
  rw [count_insert hi, count_insert hj, card_insert_of_notMem hi, card_insert_of_notMem hj]
  split_ifs <;> first | omega | linarith

/-- The correction term summed over the rows is nonpositive as soon as
the number of high rows exceeds the number of uncovered vertices. -/
theorem table_legal (hw : Weights n m w) (hf : F ⊆ LargeKT.slice n k)
    (hs : Shifted F) (hfree : ¬ HasMatching F t) :
    (table w k (k*t-1) F).Legal (range (k*t-1)) t := by
  classical
  intro A _ hdis hb I hi
  rw [card_range]
  by_contra! hbad
  have ha : ∀ i, covers w k (k*t-1) F (if i ∈ I then 1 else 0) (A i) := by
    intro i
    split
    · exact hi i ‹_›
    · exact hb i
  unfold covers at ha
  choose E he h using ha
  apply hfree
  apply prefix_allocation_core hf hs E he
  intro r hr
  have hsum := sum_le_sum (s := univ) (fun i _ => h i r hr)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_boole, filter_mem_eq_inter, univ_inter] at hsum
  have hneg : t * (k:ℝ) - (↑(∑ i, #(A i)) : ℝ) - #I ≤ 0 := by
    have hle : (k:ℝ)*t ≤ (↑(∑ i, #(A i)) : ℝ) + #I := by
      exact_mod_cast (show k*t ≤ (∑ i, #(A i)) + #I by omega)
    linarith
  have hp : (∑ i, count (A i) r) ≤ (r:ℝ) := by
    unfold count
    exact_mod_cast matching_capacity hdis r
  have hh := hsum.trans ((add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (hw.nonneg r) hneg)).trans hp)
  unfold count at hh
  exact_mod_cast hh

theorem ordered_table (hw : Weights n m w) (hm : t-1 ≤ m)
    (hf : F ⊆ LargeKT.slice n k) (hs : Shifted F) (hfree : ¬ HasMatching F t) :
    (table w k (k*t-1) F).Ordered t (k*t-1) :=
  ⟨fun _ _ => covers_mono hw (by decide), fun _ _ i _ => covers_insert hw i,
    table_legal hw hf hs hfree, covers_left w k _ F 0, covers_left w k _ F 1,
    covers_increasing hw hm 0, covers_increasing hw hm 1⟩

end
end FixT
