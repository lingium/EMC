module

public import LargeKT.Partition

/-! Move a band estimate on a zero-based interval to a common bridge for all fibers. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace LargeKT.Bridge

noncomputable section

def offset (a : ℕ) : ℕ ↪ ℕ := ⟨fun x => a+x, fun _ _ h => Nat.add_left_cancel h⟩

theorem offset_interval (a M : ℕ) : (range M).map (offset a) = Ico a (a+M) := by
  ext x
  rw [mem_map, mem_Ico]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := mem_range.mp hy
    change a ≤ a+y ∧ a+y < _
    omega
  · exact fun h => ⟨x-a, mem_range.mpr (by omega), Nat.add_sub_of_le h.1⟩

def localFamily (F : Family) (D : Edge) (a M r : ℕ) :=
  (slice M r).filter fun E => E.map (offset a) ∪ D ∈ F

theorem local_mass (F : Family) (D : Edge) (a M r : ℕ) :
    mass (slice M r) (localFamily F D a M r) = centralDensity F D a M r := by
  have hmap : centralFiber F D a M r =
      (localFamily F D a M r).map (mapEmbedding (offset a)).toEmbedding := by
    rw [centralFiber, ← offset_interval, powersetCard_map, filter_map]
    rfl
  rw [mass, inter_eq_right.mpr (show localFamily F D a M r ⊆ slice M r from filter_subset ..),
    centralDensity, hmap, card_map, card_slice]

theorem offset_prefix (E : Edge) (a j : ℕ) :
    #((E.map (offset a)) ∩ range (a+j)) = #(E ∩ range j) := by
  have he : (E.map (offset a)) ∩ range (a+j) = (E ∩ range j).map (offset a) := by
    ext x
    simp only [mem_inter, mem_map, mem_range, show ∀ y, offset a y = a + y from fun _ => rfl]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hh⟩
      exact ⟨y, ⟨hy, by omega⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by omega⟩
  rw [he, card_map]

namespace Partition

variable {M k : ℕ} {ι : Type} [Fintype ι] (g : Partition M ι)

def reindex (ι : Type) [Fintype ι] :
    BridgeSpace (Fintype.card ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι).symm

def commonMap (k : ℕ) (j : ℕ) : BridgeSpace (Fintype.card ι) →L[ℝ] ℝ :=
  (g.processMap k j).comp (reindex ι).toContinuousLinearEquiv.toContinuousLinearMap

theorem band_transfer (k a r : ℕ) (F : Family) (D : Edge) (L : ℝ) (h : EuclideanSpace ℝ ι) :
    (Measure.pi (fun _ : ι => Heat.γ)).real (g.band k (localFamily F D a M r) r L h) ≤
      (stdGaussian (BridgeSpace (Fintype.card ι))).real
        (centralBand F D a M r 1 L (g.commonMap k) ((reindex ι).symm h)) := by
  let e := reindex ι
  let φ := (fun z : ι → ℝ => e.symm (WithLp.toLp 2 z))
  let μ := Measure.pi (fun _ : ι => Heat.γ)
  have hφ : Measurable φ := by
    have hcont : Continuous φ := e.symm.continuous.comp (PiLp.continuous_toLp 2 _)
    exact hcont.measurable
  have heq : μ.map φ = stdGaussian (BridgeSpace (Fintype.card ι)) := by
    unfold φ
    rw [show (fun z : ι → ℝ => e.symm (WithLp.toLp 2 z)) = e.symm ∘ WithLp.toLp 2 by rfl,
      ← Measure.map_map e.symm.continuous.measurable (PiLp.continuous_toLp 2 _).measurable,
      show μ.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι) from map_pi_eq_stdGaussian,
      stdGaussian_map]
  rw [← heq, measureReal_def _ (centralBand ..), Measure.map_apply hφ
    (centralBand_closed ..).measurableSet]
  refine measureReal_mono ?_
  rintro z ⟨A, ha, hA⟩
  obtain ⟨has, haf⟩ := mem_inter.mp ha
  obtain ⟨hs, hr⟩ := mem_slice.mp has
  refine ⟨A.map (offset a), mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, by rw [card_map, hr]⟩,
    (mem_filter.mp haf).2⟩, ?_⟩
  · exact (map_subset_map.mpr hs).trans_eq (offset_interval ..)
  intro j hj
  have hl := hA j hj
  rw [fluct, hr, card_range] at hl
  rw [offset_prefix, one_smul, commonMap, ContinuousLinearMap.comp_apply]
  change _ ≤ _ + g.processMap k j (e (e.symm (WithLp.toLp 2 z) + e.symm h)) + _
  rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [show (j:ℝ)/M*r = (r:ℝ)/M*j by ring]
  linarith

/-- A partition satisfying these six numerical bounds supplies a single process
simultaneously for every central fiber of every admissible rank. -/
theorem toBridgeData (a R : ℕ) (hk : 0 < k) (hM : 4*k ≤ M)
    {B L ε : ℝ} {W : ι → ℝ} {h : EuclideanSpace ℝ ι}
    (hb : 0 < B) (hbk : B ≤ k) (hgap : (R : ℝ) ≤ B/2)
    (hw : ∀ i, 1 ≤ W i) (hsize : ∀ i, 2 * W i ≤ #(g.blocks i) * (k / (M:ℝ)))
    (he : (∑ i, distortion (k/(M:ℝ)) g.blocks W i) ≤ 1)
    (hshift : ∀ i, g.error B W i ≤ g.atBlock k i h + 20 * L)
    (hnorm : ‖h‖ ≤ ε) (hloss : g.totalLoss k B W ≤ ε) :
    Nonempty (BridgeData a M k R L ε) := by
  refine ⟨⟨Fintype.card ι, g.commonMap k, (reindex ι).symm h, fun _ => 1,
    by simpa using hnorm, ?_, ?_⟩⟩
  · intro r _ _
    have heps := (norm_nonneg _).trans hnorm
    simp only [sub_self, abs_zero, zero_mul]
    exact ⟨by norm_num, by norm_num, heps⟩
  · intro r hr hR F D
    have h1 := g.bridge_bound hk hM hr hb hbk ((Nat.cast_le.mpr hR).trans hgap)
      hw hsize he hshift (localFamily F D a M r)
    rw [local_mass] at h1
    exact sub_le_iff_le_add.mpr (h1.trans (add_le_add (g.band_transfer k a r F D L h) hloss))

end Partition

end

end LargeKT.Bridge
