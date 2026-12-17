module

public import LargeKT.Discard

/-! A sparse set of prefix constraints with one mesh interval of slack. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

structure CutGrid (N : ℕ) where
  a : ℕ
  w : ℕ
  step : ℕ
  count : ℕ
  early : 0 < w
  head : w ≤ a
  positive : 0 < step
  cover : a ≤ count * step
  room : 2*a < N

namespace CutGrid

variable {N k n t : ℕ} (g : CutGrid N)

def middle := N - 2*g.a

abbrev Cuts := Bool × Fin (g.count + 1)

def left : g.Cuts := (false, Fin.last _)

def right : g.Cuts := (true, 0)

def cut (q : g.Cuts) : ℕ :=
  if q.1 then g.a + g.middle + min g.a (q.2.val * g.step)
  else max g.w (min g.a (q.2.val * g.step))

theorem central_length : 0 < g.middle := Nat.sub_pos_of_lt g.room

theorem end_eq : g.a + g.middle + g.a = N := by
  have := g.room
  unfold middle
  omega

@[simp] theorem cut_left : g.cut g.left = g.a := by
  simp [cut, left, min_eq_left g.cover, max_eq_right g.head]

@[simp] theorem cut_right : g.cut g.right = g.a + g.middle := by simp [cut, right]

theorem separated (q : g.Cuts) : g.cut q ≤ g.a ∨ g.a + g.middle ≤ g.cut q := by
  have := g.head
  unfold cut
  split <;> omega

theorem bounds (q : g.Cuts) : g.w ≤ g.cut q ∧ g.cut q ≤ N := by
  have := g.head
  have := g.end_eq
  unfold cut
  split <;> omega

private theorem cover_interval {x : ℕ} (hx : x ≤ g.a) :
    ∃ j : Fin (g.count + 1),
      x ≤ min g.a (j.val*g.step) ∧ min g.a (j.val*g.step) ≤ x + g.step := by
  rcases hx.eq_or_lt with rfl | hlt
  · exact ⟨Fin.last _, by simp [min_eq_left g.cover], by simp [min_eq_left g.cover]⟩
  have hdiv := Nat.div_lt_of_lt_mul ((hlt.trans_le g.cover).trans_eq (Nat.mul_comm ..))
  have hlow := Nat.div_mul_le_self x g.step
  have hrem := Nat.mod_lt x g.positive
  have hx' := Nat.mod_add_div x g.step
  rw [Nat.mul_comm] at hx'
  refine ⟨⟨x / g.step + 1, by omega⟩, ?_⟩
  simp only [Nat.add_mul, Nat.one_mul]
  omega

theorem cover_head {x : ℕ} (hx : g.w ≤ x) (ha : x ≤ g.a) :
    ∃ q : g.Cuts, x ≤ g.cut q ∧ g.cut q ≤ x + g.step := by
  obtain ⟨j, h₁, h₂⟩ := g.cover_interval ha
  exact ⟨(false, j), by simp only [cut, Bool.false_eq_true, ↓reduceIte]; omega⟩

theorem cover_tail {x : ℕ} (hx : g.a + g.middle ≤ x) (hn : x ≤ N) :
    ∃ q : g.Cuts, x ≤ g.cut q ∧ g.cut q ≤ x + g.step := by
  have := g.end_eq
  obtain ⟨j, h₁, h₂⟩ := g.cover_interval (x := x - (g.a + g.middle)) (by omega)
  exact ⟨(true, j), by simp only [cut, ↓reduceIte]; omega⟩

def loss (t : ℕ) (L : ℝ) (q : g.Cuts) : ℝ :=
  (g.step : ℝ) / t + (if q = g.left then 100*L else 0) +
    (if q = g.right then 100*L else 0)

def capacity (t : ℕ) (L : ℝ) (q : g.Cuts) : ℝ := (g.cut q : ℝ) / t - g.loss t L q

theorem loss_total (t : ℕ) (L : ℝ) (u : g.Cuts → ℝ) :
    (∑ q, u q * g.loss t L q) = (∑ q, u q) * ((g.step : ℝ)/t) +
      100 * L * (u g.left + u g.right) := by
  simp only [loss, mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_zero]
  simp
  ring

theorem covered (t : ℕ) (ht : 0 < t) {L : ℝ} (hl : 0 ≤ L) {x : ℕ} {q : g.Cuts}
    (hq : g.cut q ≤ x + g.step) : t * g.capacity t L q ≤ x := by
  have hp := (Nat.cast_pos.mpr ht : 0 < (t : ℝ))
  have hc : (g.cut q : ℝ) ≤ (x : ℝ) + g.step := by exact_mod_cast hq
  rw [capacity, loss, mul_sub, mul_div_cancel₀ _ hp.ne', mul_add, mul_add, mul_div_cancel₀ _ hp.ne']
  split_ifs <;> linarith [mul_nonneg hp.le hl]

theorem center_capacity (t : ℕ) (ht : 0 < t) {L : ℝ} (hl : 0 ≤ L) {q : g.Cuts}
    (hq : q = g.left ∨ q = g.right) :
    t * g.capacity t L q + 100*L*t ≤ g.cut q := by
  have hp := (Nat.cast_pos.mpr ht : 0 < (t : ℝ))
  rw [capacity, loss, mul_sub, mul_div_cancel₀ _ hp.ne', mul_add, mul_add, mul_div_cancel₀ _ hp.ne']
  rcases hq with rfl | rfl <;> split_ifs <;> first | contradiction | linarith [mul_nonneg hp.le hl, Nat.cast_nonneg (α := ℝ) g.step]

theorem counts {E E' R : Edge} (he : E ∈ sectionClass n k g.a g.middle R)
    (he' : E' ∈ sectionClass n k g.a g.middle R) (q : g.Cuts) :
    #(E ∩ range (g.cut q)) = #(E' ∩ range (g.cut q)) := by
  rcases g.separated q with h | h
  · rw [section_before he h, section_before he' h]
  · rw [section_after he h, section_after he' h]

def offset (k : ℕ) (q : g.Cuts) : ℝ := if g.cut q ≤ g.a then 0 else k

theorem resource {E D : Edge} (he : E ∈ sectionClass n k g.a g.middle D)
    {R : ℕ} (hd : #D ≤ R) (q : g.Cuts) :
    |(#(E ∩ range (g.cut q)) : ℝ) - g.offset k q| ≤ R := by
  have h := (card_le_card (inter_subset_left (s₁ := D) (s₂ := range (g.cut q)))).trans hd
  rw [offset]
  split
  · rename_i hq
    rw [section_before he hq, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr h
  · rename_i hq
    rw [section_after he ((g.separated q).resolve_left hq), abs_le]
    have h₁ : k - #D + #(D ∩ range (g.cut q)) ≤ k + R := by omega
    have h₂ : k ≤ k - #D + #(D ∩ range (g.cut q)) + R := by omega
    have ha := (Nat.cast_le (α := ℝ)).mpr h₁
    have hb := (Nat.cast_le (α := ℝ)).mpr h₂
    rw [Nat.cast_add k] at ha
    rw [Nat.cast_add _ R] at hb
    constructor <;> linarith

theorem endpoints (ht : 0 < t) (hN : N + 1 = k*t) {L : ℝ} (hl : 0 ≤ L)
    (D A : Fin t → Edge) (ha : ∀ i, A i ∈ sectionClass n k g.a g.middle (D i))
    (hw : ∀ i, Disjoint (D i) (range g.w))
    (hres : ∀ q, ∑ i, ((A i ∩ range (g.cut q)).card : ℝ) ≤ t * g.capacity t L q) :
    EndpointCapacity g.a g.middle L D (fun i => k - #(D i)) := by
  have hd (i) := observed_iff.mpr (show (sectionClass n k g.a g.middle (D i)).Nonempty from
    ⟨A i, ha i⟩)
  have hmid (q : g.Cuts) (hq : q = g.left ∨ q = g.right) :
      (∑ i, ((A i ∩ range (g.cut q)).card : ℝ)) + 100 * L * t ≤ g.cut q :=
    (add_le_add (hres q) le_rfl).trans (g.center_capacity t ht hl hq)
  have hp (x) (hx : g.w ≤ x) (hex : x ≤ g.a ∨ g.a + g.middle ≤ x) (hn : x ≤ N) :
      ∑ i, #(A i ∩ range x) ≤ x := by
    obtain ⟨q, hq, hq'⟩ := hex.elim (g.cover_head hx) (fun hx' => g.cover_tail hx' hn)
    have hb := (hres q).trans (g.covered t ht hl hq')
    apply le_trans (sum_le_sum (fun i _ => card_le_card
      (inter_subset_inter_left (s := A i) (range_mono hq))))
    exact_mod_cast hb
  have hw' := g.head
  have hg := g.end_eq
  refine ⟨g.central_length, hl, fun i => (observed_data (hd i)).2.2.1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : g.w ≤ x
    · have h₁ := hp x h (.inl hx.le) (by omega)
      simpa only [fun i => section_before (ha i) hx.le] using h₁
    have hz (i) : D i ∩ range x = ∅ :=
      disjoint_iff_inter_eq_empty.mp ((hw i).mono_right (range_mono (by omega)))
    simp [hz]
  · intro x hx
    by_cases h : x ≤ N
    · have h₁ := hp x (by omega) (.inr hx.le) h
      simpa only [fun i => section_after (ha i) hx.le] using h₁
    calc
      _ ≤ ∑ _ : Fin t, k := sum_le_sum fun i _ => by
        have h₂ := card_le_card (inter_subset_left (s₁ := D i) (s₂ := range x))
        have h₃ := (observed_data (hd i)).2.1
        omega
      _ = k*t := by simp [Nat.mul_comm]
      _ ≤ x := by omega
  · have h := hmid g.left (.inl rfl)
    rw [g.cut_left] at h
    simpa only [fun i => section_before (ha i) le_rfl] using h
  · have h := hmid g.right (.inr rfl)
    rw [g.cut_right] at h
    simp only [fun i => section_after (ha i) le_rfl, fun i => root_gap (hd i),
      Nat.cast_add, sum_add_distrib] at h
    rwa [add_comm (∑ i, (#(D i ∩ range g.a) : ℝ))]

end CutGrid

end

end LargeKT
