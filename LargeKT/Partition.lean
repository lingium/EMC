module

public import LargeKT.PathBound
public import LargeKT.BridgeInput

/-! A Gaussian process on a partition with blocks ordered from either end.
The rank correction and the normal rounding are controlled separately. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace LargeKT.Bridge

noncomputable section

structure Partition (M : ℕ) (ι : Type) [Fintype ι] where
  blocks : ι → Edge
  prior : ι → Finset ι
  rev : ι → Bool
  cover : univ.biUnion blocks = range M
  disjoint : Pairwise (fun i j => Disjoint (blocks i) (blocks j))
  excluded : ∀ i, i ∉ prior i
  spans : ∀ j ≤ M, ∃ i, (prior i).biUnion blocks ⊆ window M j (rev i) ∧
    window M j (rev i) ⊆ (prior i).biUnion blocks ∪ blocks i

namespace Partition

variable {M k : ℕ} {ι : Type} [Fintype ι] (g : Partition M ι)

def prev (i : ι) := (g.prior i).biUnion g.blocks
def site (q : ι × Bool) := if q.2 then g.prev q.1 ∪ g.blocks q.1 else g.prev q.1

theorem block_sub (i : ι) : g.blocks i ⊆ range M :=
  g.cover ▸ subset_biUnion_of_mem _ (mem_univ i)

theorem site_sub (q : ι × Bool) : g.site q ⊆ range M := by
  have hp : g.prev q.1 ⊆ range M := biUnion_subset.mpr fun _ _ => g.block_sub _
  unfold site
  split
  · exact union_subset hp (g.block_sub _)
  · exact hp

theorem before_disjoint (i : ι) : Disjoint (g.prev i) (g.blocks i) := by
  apply disjoint_left.mpr
  intro x hx hi
  obtain ⟨j, hj, hjx⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (g.disjoint (ne_of_mem_of_not_mem hj (g.excluded i))) hjx hi

def sigma (k : ℕ) (i : ι) :=
  Real.sqrt (#(g.blocks i) * (k / (M:ℝ)) * (1 - k / (M:ℝ)))

def sign (i : ι) : ℝ := if g.rev i then -1 else 1

def partialSum (k : ℕ) (S : Finset ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ i ∈ S, (g.sigma k i) • EuclideanSpace.proj i

def atBlock (k : ℕ) (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  g.sign i • (g.partialSum k (g.prior i) - ((#(g.prev i) : ℝ) / M) • g.partialSum k univ)

def processMap (k : ℕ) (j : ℕ) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  if hj : j ≤ M then g.atBlock k (g.spans j hj).choose else 0

theorem partial_apply (k : ℕ) (S : Finset ι) (z : ι → ℝ) :
    g.partialSum k S (WithLp.toLp 2 z) = ∑ i ∈ S, g.sigma k i * z i := by
  rw [partialSum, sum_apply]
  rfl

def error (B : ℝ) (W : ι → ℝ) (i : ι) :=
  3 * W i + 3 * (B / M * #(g.blocks i)) + #(g.prior i) +
    (#(g.prev i) : ℝ) / M * Fintype.card ι

theorem signed_fluct {A : Edge} (ha : A ⊆ range M) (hm : 0 < M) {j : ℕ}
    (hj : j ≤ M) (i : ι) :
    fluct M (range j) A = g.sign i * fluct M (window M j (g.rev i)) A := by
  unfold sign window
  cases g.rev i
  · simp
  have h₁ : #(A ∩ (range M \ range j)) = #A - #(A ∩ range j) := by
    rw [← inter_sdiff_assoc, inter_eq_left.mpr ha, card_sdiff, inter_comm]
  have h₂ : #(range M \ range j) = M-j := by
    rw [card_sdiff_of_subset (range_mono hj), card_range, card_range]
  simp only [fluct, ↓reduceIte, h₁, h₂, card_range, Nat.cast_sub hj,
    Nat.cast_sub (card_le_card (inter_subset_left (s₁ := A) (s₂ := range j)))]
  have hp : (0:ℝ) < M := Nat.cast_pos.mpr hm
  field_simp
  ring

theorem process_bound {E A : Edge} (ha : A ⊆ range M) (he : E ⊆ range M)
    (hm : 0 < M) {B L : ℝ} {W : ι → ℝ} {z : ι → ℝ} {h : EuclideanSpace ℝ ι}
    (hclose : A ⊆ E ∨ E ⊆ A) (hB : |(#A : ℝ)-#E| ≤ B)
    (hB' : |(#A : ℝ)-k| ≤ B)
    (hrank : ∀ q, |fluct M (g.site q) A - fluct M (g.site q) E| ≤ W q.1)
    (hcross : ∀ i, ¬ crosses (k / (M:ℝ)) (g.blocks i) (W i) E)
    (hz : z ∈ box g.blocks (k / (M:ℝ)) (profile g.blocks E))
    (hshift : ∀ i, g.error B W i ≤ g.atBlock k i h + 20 * L)
    (j : ℕ) (hj : j ≤ M) :
    fluct M (range j) A ≤ g.processMap k j (WithLp.toLp 2 z + h) + 20 * L := by
  let i := (g.spans j hj).choose
  obtain ⟨hL, hD⟩ := (g.spans j hj).choose_spec
  have h₁ := cumulative_error (g.prior i) g.disjoint hz
  have h₂ := cumulative_error univ g.disjoint hz
  rw [g.cover, card_univ] at h₂
  have hp := block_interpolation hm he hL hD (g.before_disjoint i)
    hclose hB hB' (hrank (i,false)) (hrank (i,true))
    (raw_window (hcross i) (g.block_sub i) _ j) h₁ h₂
  let X := g.partialSum k (g.prior i) (WithLp.toLp 2 z) -
    (#(g.prev i) : ℝ) / M * g.partialSum k univ (WithLp.toLp 2 z)
  have her : |fluct M (window M j (g.rev i)) A - X| ≤ g.error B W i := by
    unfold X
    rw [g.partial_apply, g.partial_apply]
    exact hp
  rw [g.signed_fluct ha hm hj i, processMap, dite_eq_left hj,
    map_add]
  have hv : g.atBlock k i (WithLp.toLp 2 z) = g.sign i * X := by
    rw [atBlock, smul_apply, sub_apply,
      smul_apply, smul_eq_mul, smul_eq_mul]
  change _ ≤ g.atBlock k i (WithLp.toLp 2 z) + g.atBlock k i h + _
  rw [hv]
  have hh := hshift i
  unfold sign
  split <;> linarith [abs_le.mp her]

def rankLoss (B : ℝ) (W : ι → ℝ) :=
  ∑ q : ι × Bool, B / M * #(g.site q) / (W q.1)^2

def totalLoss (k : ℕ) (B : ℝ) (W : ι → ℝ) :=
  4 * k / B^2 + g.rankLoss B W +
  (∑ i, noise (k/(M:ℝ)) g.blocks W i) + ∑ i, distortion (k/(M:ℝ)) g.blocks W i

def band (k : ℕ) (F : Family) (r : ℕ) (L : ℝ) (h : EuclideanSpace ℝ ι) : Set (ι → ℝ) :=
  {z | ∃ A ∈ slice M r ∩ F, ∀ j ≤ M,
    fluct M (range j) A ≤ g.processMap k j (WithLp.toLp 2 z + h) + 20 * L}

theorem bridge_bound {r : ℕ} (hk : 0 < k) (hM : 4*k ≤ M) (hr : r ≤ k)
    {B L : ℝ} {W : ι → ℝ} {h : EuclideanSpace ℝ ι}
    (hb : 0 < B) (hbk : B ≤ k) (hgap : (↑(k-r : ℕ) : ℝ) ≤ B/2)
    (hw : ∀ i, 1 ≤ W i) (hsize : ∀ i, 2 * W i ≤ #(g.blocks i) * (k / (M:ℝ)))
    (he : (∑ i, distortion (k/(M:ℝ)) g.blocks W i) ≤ 1)
    (hshift : ∀ i, g.error B W i ≤ g.atBlock k i h + 20 * L) (F : Family) :
    mass (slice M r) F ≤ (Measure.pi (fun _ : ι => Heat.γ)).real (g.band k F r L h)
      + g.totalLoss k B W := by
  have hm : 0 < M := by omega
  have hp : 0 < (k : ℝ) / M := by positivity
  have hp' : (k:ℝ) / M ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast (show k*2 ≤ M by omega)
  have h₁ := rank_transfer hk hM hr hb hbk hgap F g.site (fun q => W q.1) g.site_sub
    (fun _ => hw _)
  have h₂ := grid_transfer g.cover g.disjoint hp hp' hw hsize he
    (P := rankOK M r F g.site (fun q => W q.1) B) (Z := g.band k F r L h) (by
      rintro E hE ⟨A, ha, hclose, hB, hrank⟩ hcross z hz
      obtain ⟨has, hac⟩ := mem_slice.mp (mem_inter.mp ha).1
      refine ⟨A, ha, g.process_bound has hE hm hclose (by rwa [hac]) ?_ hrank hcross hz hshift⟩
      rw [hac, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hr)), ← Nat.cast_sub hr]
      linarith)
  unfold totalLoss rankLoss
  linarith

end Partition

end

end LargeKT.Bridge
