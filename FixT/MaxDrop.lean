module

public import FixT.ScoreLimit

/-! Extract the largest downward weight without assuming a downward coordinate
exists in every dimension. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {s : ℕ} {V : Edge} {T : Table}

def Table.downSize (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  T.beta (s+1) V i + odds s*T.eta (s+1) V i

theorem Table.section_probs (hs : 3 ≤ s) (T : Table) (V : Edge) (i : ℕ) :
    T.beta (s+1) V i ∈ Set.Icc (0:ℝ) 1 ∧ T.eta (s+1) V i ∈ Set.Icc (0:ℝ) 1 := by
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hh (P : Edge → Prop) : q (s+1) * prob (s+1) (V.erase i) P ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hq.le (prob_bounds ht _ P).1,
      (mul_le_of_le_one_right hq.le (prob_bounds ht _ P).2).trans (by linarith)⟩
  exact ⟨hh _,hh _⟩

theorem Table.downSize_bounds (hs : 3 ≤ s) (T : Table) (V : Edge) (i : ℕ) :
    T.downSize s V i ∈ Set.Icc (0:ℝ) (1+odds s) := by
  obtain ⟨h₁,h₂⟩ := T.section_probs hs V i
  exact ⟨add_nonneg h₁.1 (mul_nonneg (odds_pos hs).le h₂.1),
    add_le_add h₁.2 (mul_le_of_le_one_right (odds_pos hs).le h₂.2)⟩

def Table.downSet (T : Table) (V : Edge) : Edge := by
  classical
  exact V.filter (T.Down V)

theorem Table.mem_down {i : ℕ} : i ∈ T.downSet V ↔ i ∈ V ∧ T.Down V i := by
  classical
  exact mem_filter

def Table.peak (T : Table) (s : ℕ) (V : Edge) :=
  if h : (T.downSet V).Nonempty then (T.downSet V).sup' h (T.downSize s V) else 0

theorem Table.peak_cases (T : Table) (s : ℕ) (V : Edge) :
    T.peak s V = 0 ∨ ∃ i ∈ V, T.Down V i ∧ T.peak s V = T.downSize s V i := by
  unfold peak
  split
  · rename_i h
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' h (T.downSize s V)
    exact .inr ⟨i,(mem_down.mp hi).1,(mem_down.mp hi).2,he⟩
  exact .inl rfl

theorem Table.peak_max {i : ℕ} (hi : i ∈ V) (hd : T.Down V i) (s : ℕ) :
    T.downSize s V i ≤ T.peak s V := by
  have hh := mem_down.mpr ⟨hi,hd⟩
  rw [peak,dite_eq_left (show (T.downSet V).Nonempty from ⟨i,hh⟩)]
  exact le_sup' (T.downSize s V) hh

namespace Chain
variable (b : Chain s)

def peakAt (n : ℕ) := (b.T n).peak s (b.V n)
def m := along.limUnder b.peakAt
def marked (i : ℕ → ℕ) :=
  ∀ᶠ n in along, i n ∈ b.V n ∧ (b.T n).Down (b.V n) (i n) ∧
    b.peakAt n = (b.T n).downSize s (b.V n) (i n)

theorem peak_limit (hs : 3 ≤ s) : Converges b.peakAt b.m ∧ 0 ≤ b.m := by
  obtain ⟨r,h,hr⟩ := bounded_limit (f := b.peakAt) (a := 0) (b := 1+odds s)
    (Eventually.of_forall fun n => by
      rcases (b.T n).peak_cases s (b.V n) with h | ⟨i,_,_,h⟩
      · rw [peakAt,h]
        exact ⟨le_rfl,add_nonneg zero_le_one (odds_pos hs).le⟩
      · rw [peakAt,h]
        exact Table.downSize_bounds hs ..)
  rw [m,hr.limUnder_eq]
  exact ⟨hr,h.1⟩

theorem mark (hs : 3 ≤ s) (hm : 0 < b.m) : ∃ i, b.marked i := by
  classical
  let P := fun n i => i ∈ b.V n ∧ (b.T n).Down (b.V n) i ∧
    b.peakAt n = (b.T n).downSize s (b.V n) i
  refine ⟨fun n => if h : ∃ i, P n i then h.choose else 0,?_⟩
  filter_upwards [(b.peak_limit hs).1.eventually_const_lt hm] with n hn
  have he : ∃ i, P n i := ((b.T n).peak_cases s (b.V n)).resolve_left hn.ne'
  exact (dite_eq_left he) ▸ he.choose_spec

theorem cap_at (hs : 3 ≤ s) (n : ℕ) {i : ℕ} (hi : i ∈ b.V n) (hd : (b.T n).Down (b.V n) i) :
    (1+p s)*odds s * (b.T n).eta (s+1) (b.V n) i ≤ b.peakAt n + b.error n := by
  have he := (b.delete n) i hi hd
  have hm : (b.T n).downSize s (b.V n) i ≤ b.peakAt n := Table.peak_max hi hd s
  have hl := ((b.T n).section_probs hs (b.V n) i).2.1
  have hc := mul_le_mul_of_nonneg_right (odds_strict hs).le (mul_nonneg (probs hs).1.le hl)
  unfold Table.downSize at hm
  linarith only [he,hm,hc]

end Chain
end
end FixT
