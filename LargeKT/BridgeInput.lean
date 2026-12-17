module

public import LargeKT.Grid

/-! Common Gaussian input to the central fibers. -/

@[expose] public section

open Finset ProbabilityTheory MeasureTheory

namespace LargeKT

noncomputable section

abbrev BridgeSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The finite-dimensional, many-set Gaussian inequality used for synchronization. -/
def GaussianSumInequality : Prop :=
  ∀ d t : ℕ, EhrhardBorell (Fin t) (stdGaussian (BridgeSpace d)) normalCDF

/-- The conclusion needed from the local bridge estimate, expressed using
measurable bands. The same bridge and shift are used for every admissible rank. -/
structure BridgeData (a M k R : ℕ) (L ε : ℝ) where
  dim : ℕ
  G : ℕ → BridgeSpace dim →L[ℝ] ℝ
  shift : BridgeSpace dim
  scale : ℕ → ℝ
  small : ‖shift‖ ≤ ε
  widths : ∀ r, r ≤ k → k - r ≤ R → 1/2 ≤ scale r ∧ scale r ≤ 2 ∧
    |scale r - 1| * |normalQuantile ε| ≤ ε
  band : ∀ r, r ≤ k → k - r ≤ R → ∀ (F : Family) (D : Edge),
    centralDensity F D a M r - ε ≤
      (stdGaussian (BridgeSpace dim)).real (centralBand F D a M r (scale r) L G shift)

/-- The rank bound R is chosen after the precision and the endpoint cutoff.
There is no upper bound on M relative to k. -/
def LocalBridge : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/100 →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℕ, ∃ K : ℕ, ∀ a M k : ℕ, K ≤ k → 4*k ≤ M →
      Nonempty (BridgeData a M k R L ε)

theorem quantile_window {ε x : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (h1 : 3 * ε < x) (h2 : x ≤ 1) :
    |normalQuantile (x - 2*ε)| ≤ |normalQuantile ε| := by
  have he := normalCDF_quantile hε (by linarith)
  have hx := normalCDF_quantile (show 0 < x - 2*ε by linarith) (by linarith)
  have hlow : normalQuantile ε ≤ normalQuantile (x - 2*ε) :=
    normalCDF_strictMono.le_iff_le.mp (by rw [hx, he]; linarith)
  have hup : normalQuantile (x - 2*ε) ≤ -normalQuantile ε :=
    normalCDF_strictMono.le_iff_le.mp (by rw [hx, normalCDF_neg, he]; linarith)
  rw [abs_le]
  constructor <;> linarith [neg_le_abs (normalQuantile ε)]

namespace CutGrid

variable {b : CriticalExample} {L ε : ℝ} {R : ℕ} (g : CutGrid b.coreSize)

def types (R : ℕ) (ε : ℝ) :=
  retained b.F b.n b.k g.a g.middle g.w R ε

def omitted (R : ℕ) (ε : ℝ) :=
  3 * ε + (g.w : ℝ) / b.t + (↑(b.n - g.middle : ℕ) : ℝ) / b.t / R

theorem inside : g.a + g.middle ≤ b.n := by have := g.end_eq; have := b.core_le; omega

theorem retained_mass (hR : 0 < R) (hε : 0 < ε) :
    let T := g.types R ε
    let B : T → Family := fun i => sectionClass b.n b.k g.a g.middle i.val
    (#(b.F \ univ.biUnion B) : ℝ) ≤ g.omitted R ε * #(slice b.n b.k) := by
  intro T B
  have hk := b.hk
  have ht := b.ht
  have hd : mass (slice b.n b.k) (b.F \ univ.biUnion B) ≤ g.omitted R ε :=
    discard_mass (by omega) (by omega) b.hn b.uniform g.inside hR hε.le
  have hp : (0 : ℝ) < #(slice b.n b.k) := by rw [card_slice]; exact b.total_pos
  rw [mass, inter_eq_right.mpr ((sdiff_subset ..).trans b.uniform), div_le_iff₀ hp] at hd
  exact hd

theorem types_nonempty (hb : b.Regular) (hR : 0 < R) (hε : 0 < ε)
    (hl : g.omitted R ε ≤ 1/2) : Nonempty (g.types R ε) := by
  have h := g.retained_mass hR hε
  by_contra! hno
  simp at h
  have hex : clique b.k b.t < #b.F := (le_max_left ..).trans_lt b.excess
  have hc : b.n.choose b.k < 2 * #b.F := by have := hb.cliqueRatio; omega
  have hc' : (b.n.choose b.k : ℝ) < 2 * #b.F := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hl b.total_pos.le]

theorem observed_type (i : g.types R ε) : i.val ∈ observed b.n b.k g.a g.middle :=
  (mem_filter.mp i.property).1

def representative (i : g.types R ε) := Classical.choose (observed_iff.mp (g.observed_type i))

theorem representative_mem (i : g.types R ε) :
    g.representative i ∈ sectionClass b.n b.k g.a g.middle i.val :=
  Classical.choose_spec (observed_iff.mp (g.observed_type i))

theorem type_cap (i : g.types R ε) : #i.val ≤ R := (mem_filter.mp i.property).2.2.1

theorem type_dense (i : g.types R ε) :
    3 * ε < centralDensity b.F i.val g.a g.middle (b.k - #i.val) :=
  (mem_filter.mp i.property).2.2.2

variable (B : BridgeData g.a g.middle b.k R L ε)

theorem width_control (i : g.types R ε) :
    1/2 ≤ B.scale (b.k - #i.val) ∧ B.scale (b.k - #i.val) ≤ 2 ∧
      |B.scale (b.k - #i.val) - 1| * |normalQuantile ε| ≤ ε :=
  B.widths _ (Nat.sub_le ..) (by have := g.type_cap i; omega)

def system (hb : b.Regular) (hL : 0 ≤ L) (hR : 0 < R)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (B : BridgeData g.a g.middle b.k R L ε) :
    Fibers b (g.types R ε) g.Cuts where
  source i := sectionClass b.n b.k g.a g.middle i.val
  repr := g.representative
  target i := i.val
  rank i := b.k - #i.val
  width i := B.scale (b.k - #i.val)
  reward i := B.scale (b.k - #i.val) *
    normalQuantile (centralDensity b.F i.val g.a g.middle (b.k - #i.val) - 2*ε)
  cut := g.cut
  capacity := g.capacity b.t L
  offset := g.offset b.k
  loss := g.loss b.t L
  a := g.a
  M := g.middle
  m := g.a
  L := L
  R := R
  B := 2 * |normalQuantile ε|
  ε := ε
  ρ := ε
  discarded := g.omitted R ε
  rewardError := ε
  repr_rank i := (mem_slice.mp (mem_filter.mp (g.representative_mem i)).1).2
  source_subset _ := filter_subset ..
  disjoint := fun _ _ hij => section_disjoint b.n b.k g.a g.middle (Subtype.val_injective.ne hij)
  omitted := g.retained_mass hR hε
  counts := fun i _ he => g.counts he (g.representative_mem i)
  dominates := fun i => (section_fraction g.inside (g.observed_type i) b.F).le
  good i := by linarith [g.type_dense i]
  εpos := hε
  scale i := by linarith [(g.width_control B i).1]
  balanced f i := by
    have hlarge := hb.large
    have h₀ : (1000 : ℝ) ≤ b.t := by exact_mod_cast hlarge
    have h₁ := sum_le_sum (s := univ) (fun j _ => (g.width_control B (f j)).1)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
    linarith [(g.width_control B (f i)).2.1]
  cut_bounds q := ⟨g.early.trans_le (g.bounds q).1, (g.bounds q).2⟩
  middle := by have := g.room; omega
  buffer _ := by unfold capacity; linarith
  resources i := g.resource (g.representative_mem i) (g.type_cap i)
  rewards i := by
    obtain ⟨h1, h2, -⟩ := g.width_control B i
    rw [abs_mul, abs_of_pos (by linarith : 0 < B.scale (b.k - #i.val))]
    exact mul_le_mul h2 (quantile_window hε hε' (g.type_dense i) (centralDensity_le_one ..))
      (abs_nonneg _) (by norm_num)
  reward_lower i := by
    have hq := quantile_window hε hε' (g.type_dense i) (centralDensity_le_one ..)
    have h := (mul_le_mul_of_nonneg_left hq (abs_nonneg (B.scale (b.k - #i.val) - 1))).trans
      (g.width_control B i).2.2
    rw [← abs_mul] at h
    linarith [(abs_le.mp h).1]
  reward_upper _ := le_rfl
  endpoints f h := by
    have ht := b.ht
    have hk := b.hk
    have hn : b.coreSize + 1 = b.k * b.t :=
      Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
    exact g.endpoints (by omega) hn hL (fun i => (f i).val) (fun i => g.representative (f i))
      (fun i => g.representative_mem (f i))
      (fun i => (mem_filter.mp (f i).property).2.1) h

def bands (hb : b.Regular) (hL : 0 ≤ L) (hR : 0 < R)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (B : BridgeData g.a g.middle b.k R L ε) :
    (g.system hb hL hR hε hε' B).Bands (BridgeSpace B.dim) where
  G := B.G
  h := B.shift
  shift := B.small
  measure i := B.band _ (Nat.sub_le ..) (by have := g.type_cap i; omega) b.F i.val

end CutGrid

end

end LargeKT
