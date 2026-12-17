module

public import FixT.ThreeForms
public import FixT.Table

/-!
# The seven admissible colour patterns

The table entries are derived from the unsymmetrised observables, by averaging
over the six permutations. The law of the ordered triple can be any weighted
finite law invariant under this averaging.
-/

@[expose] public section

open Finset LargeKT

namespace FixT.Three

inductive State where
  | s000 | s001 | s002 | s011 | s012 | s022 | s111
  deriving DecidableEq

open State

abbrev Word := Fin 3 × Fin 3 × Fin 3

def sample : State → Word
  | s000 => (0,0,0)
  | s001 => (0,0,1)
  | s002 => (0,0,2)
  | s011 => (0,1,1)
  | s012 => (0,1,2)
  | s022 => (0,2,2)
  | s111 => (1,1,1)

abbrev Admissible (x : Word) : Prop :=
  x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0 ∨ x = (1,1,1)

def classify (x : Word) : State :=
  let b := (if x.1 = 0 then 0 else 1 : ℕ) + (if x.2.1 = 0 then 0 else 1) +
    (if x.2.2 = 0 then 0 else 1)
  let k := (if x.1 = 2 then 1 else 0 : ℕ) + (if x.2.1 = 2 then 1 else 0) +
    (if x.2.2 = 2 then 1 else 0)
  if b = 0 then s000
  else if b = 1 then if k = 0 then s001 else s002
  else if b = 2 then if k = 0 then s011 else if k = 1 then s012 else s022
  else s111

private theorem classify_perm : ∀ x : Word, Admissible x →
    let (a,b,c) := sample (classify x)
    x = (a,b,c) ∨ x = (a,c,b) ∨ x = (b,a,c) ∨ x = (b,c,a) ∨ x = (c,a,b) ∨ x = (c,b,a) := by
  decide

noncomputable section

def level (T : Table) (Y : Edge) : Fin 3 := by
  classical
  exact if T.K Y then 2 else if T.B Y then 1 else 0

/-- Exhaustion of the ground means that a positive row cannot be high
when both other rows are positive. -/
theorem partition_admissible {T : Table} {V : Edge} (ht : T.Legal V 3)
    (hsub : ∀ Y ⊆ V, T.K Y → T.B Y) (A : Fin 3 → Edge) (ha : ∀ i, A i ⊆ V)
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hs : ∑ i, #(A i) = #V) :
    Admissible (level T (A 0), level T (A 1), level T (A 2)) := by
  classical
  by_cases h : ∀ i, T.B (A i)
  · have hone (i : Fin 3) : level T (A i) = 1 := by
      have hk : ¬T.K (A i) := by
        intro he
        have hx := ht A ha hd h {i} (by simpa)
        rw [card_singleton, hs] at hx
        omega
      simp [level, hk, h i]
    exact .inr (.inr (.inr (by simp [hone])))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : level T (A i) = 0 := by
      simp [level, hi, mt (hsub _ (ha i)) hi]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact .inl hz
    · exact .inr (.inl hz)
    · exact .inr (.inr (.inl hz))

def sym (f : Word → ℝ) (x : Word) : ℝ :=
  let (a,b,c) := x
  (f (a,b,c) + f (a,c,b) + f (b,a,c) + f (b,c,a) + f (c,a,b) + f (c,b,a))/6

theorem sym_classify (f : Word → ℝ) {x : Word} (hx : Admissible x) :
    sym f x = sym f (sample (classify x)) := by
  have h := classify_perm x hx
  generalize sample (classify x) = y at h ⊢
  obtain ⟨a,b,c⟩ := y
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold sym <;> ring

def pos (x : Fin 3) : ℝ := if x = 0 then 0 else 1
def high (x : Fin 3) : ℝ := if x = 2 then 1 else 0

def pairQ (a b : Fin 3) : ℝ := pos a * pos b
def pairP (a b : Fin 3) : ℝ := high a * high b + pos a * high b + high a * pos b

def B (x : Word) := pos x.1
def K (x : Word) := high x.1
def Q (x : Word) := pairQ x.1 x.2.1
def P (x : Word) := pairP x.1 x.2.1
def R (x : Word) := integrand (B x) (K x) (pos x.2.1) (high x.2.1)
  (Q x) (P x) (pairQ x.2.1 x.2.2) (pairP x.2.1 x.2.2)

def row : State → ℝ × ℝ × ℝ × ℝ × ℝ
  | s000 => (0,0,0,0,0)
  | s001 => (1,0,0,0,38)
  | s002 => (1,1,0,0,102)
  | s011 => (2,0,1,0,97)
  | s012 => (2,1,1,1,147)
  | s022 => (2,2,1,3,148)
  | s111 => (3,0,3,0,195)

theorem row_eq (s : State) :
    (3*sym B (sample s), 3*sym K (sample s), 3*sym Q (sample s),
      3*sym P (sample s), 3*sym R (sample s)) = row s := by
  cases s <;> norm_num [sample, sym, row, B, K, Q, P, R, pos, high, pairQ, pairP,
    integrand, termA, termB, termC, termD]

abbrev Masses := State → ℝ

def total (π : Masses) :=
  π s000 + π s001 + π s002 + π s011 + π s012 + π s022 + π s111

def meanB (π : Masses) :=
  (π s001 + π s002 + 2*π s011 + 2*π s012 + 2*π s022 + 3*π s111)/3

def meanK (π : Masses) := (π s002 + π s012 + 2*π s022)/3
def meanQ (π : Masses) := (π s011 + π s012 + π s022 + 3*π s111)/3
def meanP (π : Masses) := (π s012 + 3*π s022)/3
def meanR (π : Masses) :=
  (38*π s001 + 102*π s002 + 97*π s011 + 147*π s012 + 148*π s022 + 195*π s111)/3

def mix (π : Masses) (g : State → ℝ) :=
  π s000*g s000 + π s001*g s001 + π s002*g s002 + π s011*g s011 +
    π s012*g s012 + π s022*g s022 + π s111*g s111

structure Probability (π : Masses) : Prop where
  nn : ∀ s, 0 ≤ π s
  norm : total π = 1

variable {ι : Type*} {S : Finset ι} {w : ι → ℝ} {X : ι → Word}

def mean (S : Finset ι) (w : ι → ℝ) (X : ι → Word) (f : Word → ℝ) :=
  ∑ i ∈ S, w i * f (X i)

def masses (S : Finset ι) (w : ι → ℝ) (X : ι → Word) (s : State) :=
  ∑ i ∈ S, if classify (X i) = s then w i else 0

theorem mix_masses (S : Finset ι) (w : ι → ℝ) (X : ι → Word) (g : State → ℝ) :
    mix (masses S w X) g = ∑ i ∈ S, w i * g (classify (X i)) := by
  simp only [mix, masses, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : classify (X i) <;> simp

theorem masses_probability (hw : ∀ i ∈ S, 0 ≤ w i) (hn : ∑ i ∈ S, w i = 1)
    (X : ι → Word) : Probability (masses S w X) := by
  constructor
  · intro s
    apply sum_nonneg
    intro i hi
    split
    · exact hw i hi
    · exact le_rfl
  · simpa only [mix, total, mul_one, hn] using mix_masses S w X (fun _ => 1)

/-- Invariance under colour permutations is only needed for the five displayed
moments. It can be supplied for every real observable at once. -/
def Exchangeable (S : Finset ι) (w : ι → ℝ) (X : ι → Word) : Prop :=
  ∀ f, mean S w X f = mean S w X (sym f)

theorem average_rows (hx : ∀ i ∈ S, Admissible (X i)) (he : Exchangeable S w X)
    (f : Word → ℝ) (g : State → ℝ) (hr : ∀ s, 3*sym f (sample s) = g s) :
    mean S w X f = mix (masses S w X) g / 3 := by
  rw [he, mix_masses, eq_div_iff (by norm_num : (3:ℝ) ≠ 0), mean, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [sym_classify f (hx i hi), ← hr]
  ring

theorem mean_table (hx : ∀ i ∈ S, Admissible (X i)) (he : Exchangeable S w X) :
    let π := masses S w X
    mean S w X B = meanB π ∧ mean S w X K = meanK π ∧
      mean S w X Q = meanQ π ∧ mean S w X P = meanP π ∧ mean S w X R = meanR π := by
  intro π
  rw [average_rows hx he B (fun s => (row s).1) (fun s => congrArg (fun x => x.1) (row_eq s)),
    average_rows hx he K (fun s => (row s).2.1) (fun s => congrArg (fun x => x.2.1) (row_eq s)),
    average_rows hx he Q (fun s => (row s).2.2.1) (fun s => congrArg (fun x => x.2.2.1) (row_eq s)),
    average_rows hx he P (fun s => (row s).2.2.2.1) (fun s => congrArg (fun x => x.2.2.2.1) (row_eq s)),
    average_rows hx he R (fun s => (row s).2.2.2.2) (fun s => congrArg (fun x => x.2.2.2.2) (row_eq s))]
  simp only [π, mix, row, meanB, meanK, meanQ, meanP, meanR]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

end
end FixT.Three
