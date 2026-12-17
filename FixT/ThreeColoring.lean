module

public import FixT.ThreeConstants
public import FixT.Noise

/-!
# From an actual legal table to the seven-state law

An ordered partition is encoded by its first two disjoint rows. Swapping
these two rows or interchanging the last two rows preserves the uniform law.
Conditioning on the first row leaves independent fair bits on its complement.
-/

@[expose] public section

open Finset LargeKT LargeKT.Bridge

namespace FixT.Three

noncomputable section

abbrev Rows := Σ _ : Edge, Edge

def partitions (V : Edge) : Finset Rows :=
  V.powerset.sigma fun A => (V \ A).powerset

def last (V : Edge) (s : Rows) := (V \ s.1) \ s.2

def word (V : Edge) (T : Table) (s : Rows) : Word :=
  (level T s.1, level T s.2, level T (last V s))

def atom (V : Edge) (_ : Rows) := (1/3 : ℝ)^#V

def law (V : Edge) (T : Table) := masses (partitions V) (atom V) (word V T)
def expect (V : Edge) (T : Table) (f : Word → ℝ) :=
  mean (partitions V) (atom V) (word V T) f

variable {s : Rows} {V : Edge} {T : Table}

theorem mem_partitions : s ∈ partitions V ↔ s.1 ⊆ V ∧ s.2 ⊆ V \ s.1 := by
  simp [partitions]

def swap₁ (s : Rows) : Rows := ⟨s.2, s.1⟩
def swap₂ (V : Edge) (s : Rows) : Rows := ⟨s.1, last V s⟩

theorem mem_swap₁ (hs : s ∈ partitions V) : swap₁ s ∈ partitions V := by
  obtain ⟨ha,hb⟩ := mem_partitions.mp hs
  exact mem_partitions.mpr ⟨hb.trans (sdiff_subset ..), fun i hi =>
    mem_sdiff.mpr ⟨ha hi, fun h => (mem_sdiff.mp (hb h)).2 hi⟩⟩

theorem mem_swap₂ (hs : s ∈ partitions V) : swap₂ V s ∈ partitions V :=
  mem_partitions.mpr ⟨(mem_partitions.mp hs).1, sdiff_subset ..⟩

theorem last_swap₂ (hs : s ∈ partitions V) : last V (swap₂ V s) = s.2 := by
  unfold last swap₂
  simp only [last, sdiff_sdiff_self_left, inter_eq_right.mpr (mem_partitions.mp hs).2]

private theorem expect_swap₁ (V : Edge) (T : Table) (f : Word → ℝ) :
    expect V T f = expect V T (fun x => f (x.2.1, x.1, x.2.2)) := by
  unfold expect mean
  refine sum_bij' (fun s _ => swap₁ s) (fun s _ => swap₁ s)
    (fun _ hs => mem_swap₁ hs) (fun _ hs => mem_swap₁ hs)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro s _
  have h : last V (swap₁ s) = last V s := by
    ext i
    simp [last,swap₁]
    tauto
  unfold word
  rw [h]
  rfl

private theorem expect_swap₂ (V : Edge) (T : Table) (f : Word → ℝ) :
    expect V T f = expect V T (fun x => f (x.1, x.2.2, x.2.1)) := by
  have hinv (s : Rows) (hs : s ∈ partitions V) : swap₂ V (swap₂ V s) = s := by
    change (⟨s.1, last V (swap₂ V s)⟩ : Rows) = _
    rw [last_swap₂ hs]
  unfold expect mean
  refine sum_bij' (fun s _ => swap₂ V s) (fun s _ => swap₂ V s)
    (fun _ hs => mem_swap₂ hs) (fun _ hs => mem_swap₂ hs) hinv hinv ?_
  intro s hs
  unfold word
  rw [last_swap₂ hs]
  rfl

theorem exchange (V : Edge) (T : Table) :
    Exchangeable (partitions V) (atom V) (word V T) := by
  intro f
  let g := fun x : Word => f (x.2.1, x.1, x.2.2)
  let h := fun x : Word => f (x.1, x.2.2, x.2.1)
  have h1 := expect_swap₁ V T f
  have h2 := expect_swap₂ V T f
  have h3 := h1.trans (expect_swap₂ V T g)
  have h4 := h2.trans (expect_swap₁ V T h)
  have h5 := h3.trans (expect_swap₁ V T (fun x => f (x.2.2, x.1, x.2.1)))
  unfold g h at *
  unfold expect mean at *
  simp only [sym, div_eq_mul_inv, ← mul_assoc, mul_add, sum_add_distrib, ← sum_mul, Prod.eta] at *
  linarith only [h1,h2,h3,h4,h5]

theorem admissible (h : T.Legal V 3) (hb : ∀ A ⊆ V, T.K A → T.B A)
    (hs : s ∈ partitions V) : Admissible (word V T s) := by
  obtain ⟨ha,hb'⟩ := mem_partitions.mp hs
  have h₁ : Disjoint s.1 s.2 := disjoint_right.mpr fun _ hx => (mem_sdiff.mp (hb' hx)).2
  have h₂ : Disjoint s.1 (last V s) :=
    disjoint_right.mpr fun _ hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).2
  have h₃ : Disjoint s.2 (last V s) :=
    disjoint_right.mpr fun _ hx => (mem_sdiff.mp hx).2
  let A : Fin 3 → Edge := ![s.1,s.2,last V s]
  apply partition_admissible h hb A
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact ha
    · exact hb'.trans (sdiff_subset ..)
    · exact (sdiff_subset ..).trans (sdiff_subset ..)
  · intro i j hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      first | exact (hij rfl).elim | exact h₁ | exact h₂ | exact h₃ |
        exact h₁.symm | exact h₂.symm | exact h₃.symm
  · rw [Fin.sum_univ_three]
    change #(s.1) + #(s.2) + #(last V s) = #V
    rw [last,card_sdiff_of_subset hb',card_sdiff_of_subset ha]
    have hb'' := card_le_card hb'
    rw [card_sdiff_of_subset ha] at hb''
    have := card_le_card ha
    omega

private theorem split_atom {A D : Edge} (ha : A ⊆ V) (hd : D ⊆ V \ A) :
    weight (p 3) V A * weight (1/2) (V \ A) D = (1/3 : ℝ)^#V := by
  have h := card_le_card hd
  have h' := card_le_card ha
  unfold weight
  rw [show 1 - 1/2 = (1/2:ℝ) by norm_num, ← pow_add, Nat.add_sub_of_le h,
    card_sdiff_of_subset ha, mul_assoc, ← mul_pow, show p 3 = 1/3 by norm_num [p],
    show ((1 - 1/3)*(1/2):ℝ) = 1/3 by norm_num, ← pow_add, Nat.add_sub_of_le h']

theorem conditional (V : Edge) (f : Rows → ℝ) :
    ∑ s ∈ partitions V, atom V s * f s =
      bern (p 3) V (fun A => bern (1/2) (V \ A) (fun D => f ⟨A,D⟩)) := by
  unfold partitions bern
  rw [sum_sigma]
  refine sum_congr rfl fun A ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D hd => ?_
  rw [← mul_assoc, split_atom (mem_powerset.mp ha) (mem_powerset.mp hd)]
  rfl

theorem law_probability (V : Edge) (T : Table) : Probability (law V T) := by
  apply masses_probability (fun i _ => by unfold atom; positivity)
  simpa only [mul_one, bern_one] using conditional V (fun _ => 1)

theorem pos_level (hb : ∀ A ⊆ V, T.K A → T.B A) (A : Edge) (ha : A ⊆ V) :
    pos (level T A) = flag (T.B A) := by
  classical
  by_cases hA : T.K A
  · simp [pos, level, hA, flag_of _ (hb A ha hA)]
  · by_cases hB' : T.B A <;> simp [pos, level, hA, hB', flag]

theorem high_level (T : Table) (A : Edge) : high (level T A) = flag (T.K A) := by
  classical
  by_cases hK : T.K A <;> by_cases hB : T.B A <;> simp [high, level, flag, hK, hB]

theorem law_moments (h : T.Legal V 3) (hb : ∀ A ⊆ V, T.K A → T.B A) :
    meanB (law V T) = prob 3 V T.B ∧ meanK (law V T) = prob 3 V T.K ∧
    meanQ (law V T) = Cube.pair (p 3) V (fun A => flag (T.B A))
      (Cube.disjointAvg (1/2) V (fun A => flag (T.B A))) ∧
    meanP (law V T) = expect V T P ∧ meanR (law V T) = expect V T R := by
  obtain ⟨hB,hK,hQ,hP,hR⟩ := mean_table (fun _ hs => admissible h hb hs) (exchange V T)
  refine ⟨hB.symm.trans ?_, hK.symm.trans ?_, hQ.symm.trans ?_, hP.symm, hR.symm⟩
  · rw [mean, conditional]
    apply bern_congr
    intro A ha
    simp only [B, word, pos_level hb A ha, bern_const]
  · rw [mean, conditional]
    simp only [K, word, high_level, bern_const, prob]
  · rw [mean, conditional, Cube.pair]
    apply bern_congr
    intro A ha
    rw [Cube.disjointAvg, ← bern_mul]
    apply bern_congr
    intro D hd
    simp only [Q, word, pairQ, pos_level hb A ha, pos_level hb D (hd.trans (sdiff_subset ..))]

theorem law_score {N : ℕ} (h : T.Ordered 3 N) :
    score (law (range N) T) = T.score 3 N := by
  obtain ⟨hB,hK,_⟩ := law_moments h.legal h.nested
  rw [score, hB, hK, Table.score, Table.middle, Table.positive, Table.high,
    show x 3 = 5/9 by norm_num [x,q]]

end
end FixT.Three
