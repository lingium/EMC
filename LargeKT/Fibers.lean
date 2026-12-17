module

public import LargeKT.Envelope
public import LargeKT.GaussianShift

/-! The finite interface between actual fibers, integer row choices, separation
and scalar upper envelopes. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace LargeKT

noncomputable section

variable {T Q V : Type} [Fintype T] [Fintype Q]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {b : CriticalExample}

/-- Finite type data with source classes of k-sets and actual target fibers.
The two need only have comparable densities. -/
structure Fibers (b : CriticalExample) (T Q : Type) [Fintype Q] [Fintype T] where
  source : T → Family
  repr : T → Edge
  target : T → Edge
  rank : T → ℕ
  width : T → ℝ
  reward : T → ℝ
  cut : Q → ℕ
  capacity : Q → ℝ
  offset : Q → ℝ
  loss : Q → ℝ
  a : ℕ
  M : ℕ
  m : ℕ
  L : ℝ
  R : ℝ
  B : ℝ
  ε : ℝ
  ρ : ℝ
  discarded : ℝ
  rewardError : ℝ
  repr_rank : ∀ τ, #(repr τ) = b.k
  source_subset : ∀ τ, source τ ⊆ slice b.n b.k
  disjoint : Pairwise (fun i j => Disjoint (source i) (source j))
  omitted : (#(b.F \ univ.biUnion source) : ℝ) ≤ discarded * #(slice b.n b.k)
  counts : ∀ τ, ∀ E ∈ source τ, ∀ q, #(E ∩ range (cut q)) = #(repr τ ∩ range (cut q))
  dominates : ∀ τ, (#(source τ ∩ b.F) : ℝ) ≤ #(source τ) *
    centralDensity b.F (target τ) a M (rank τ)
  good : ∀ τ, 2 * ε < centralDensity b.F (target τ) a M (rank τ)
  εpos : 0 < ε
  scale : ∀ τ, 0 < width τ
  balanced : ∀ f : Fin b.t → T, ∀ i, 2 * width (f i) ≤ ∑ j, width (f j)
  cut_bounds : ∀ q, 0 < cut q ∧ cut q ≤ b.coreSize
  middle : m < b.coreSize
  buffer : ∀ q, (cut q : ℝ) / b.t - capacity q ≤ loss q
  resources : ∀ τ q, |((repr τ ∩ range (cut q)).card : ℝ) - offset q| ≤ R
  rewards : ∀ τ, |reward τ| ≤ B
  reward_lower : ∀ τ, normalQuantile (centralDensity b.F (target τ) a M (rank τ) - 2 * ε)
    ≤ reward τ + rewardError
  reward_upper : ∀ τ, reward τ ≤ width τ *
    normalQuantile (centralDensity b.F (target τ) a M (rank τ) - 2 * ε)
  endpoints : ∀ f : Fin b.t → T,
    (∀ q, ∑ i, ((repr (f i) ∩ range (cut q)).card : ℝ) ≤ b.t * capacity q) →
      EndpointCapacity a M L (target ∘ f) (rank ∘ f)

namespace Fibers

variable (c : Fibers b T Q)

/-- The bridge hypothesis is only a lower bound on the Gaussian measure of
the set with witnesses. No measurable selection of witnesses is used. -/
structure Bands (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] where
  G : ℕ → V →L[ℝ] ℝ
  h : V
  shift : ‖h‖ ≤ c.ρ
  measure : ∀ τ, centralDensity b.F (c.target τ) c.a c.M (c.rank τ) - c.ε ≤
    (stdGaussian V).real (centralBand b.F (c.target τ) c.a c.M
      (c.rank τ) (c.width τ) c.L G h)

theorem infeasible (ho : b.Ordinary) (bands : c.Bands V)
    (heb : EhrhardBorell (Fin b.t) (stdGaussian V) normalCDF) :
    ¬ ∃ f : Fin b.t → T,
      (∀ q, ∑ i, ((c.repr (f i) ∩ range (c.cut q)).card : ℝ) ≤ b.t * c.capacity q) ∧
      b.t * c.ρ < ∑ i, c.reward (f i) := by
  rintro ⟨f, hres, hr⟩
  apply ho.free
  apply matching_of_ehrhard_borell_and_bands heb b.shifted (c.endpoints f hres) bands.G
    bands.shift c.εpos (c.width ∘ f) (fun i => c.scale _) (c.balanced f)
    (fun i => bands.measure _) (fun i => c.good _)
  exact hr.trans_le (sum_le_sum fun i _ => c.reward_upper (f i))

def cost (u : Q → ℝ) (σ S : ℝ) :=
  (prefixPrice c.cut u c.m / b.t + separationCost b.t u c.loss σ c.ρ c.R c.B) / S

theorem score_constant (τ : T) {E : Edge} (he : E ∈ c.source τ)
    (u : Q → ℝ) (S : ℝ) :
    let w := fun i => priceDeviation c.cut u c.m i / S
    let r := prefixPrice c.cut u c.m / S
    rowScore b.coreSize b.t w r E = rowScore b.coreSize b.t w r (c.repr τ) := by
  have ht := b.ht
  have hk := b.hk
  have ht' : 0 < b.t := by omega
  have hN : b.coreSize + 1 = b.k * b.t :=
    Nat.sub_add_cancel (Nat.mul_pos (by omega) ht')
  have hh (A) (ha : #A = b.k) :=
    centered_prefixPrice ht' hN (fun q => (c.cut_bounds q).2) u A ha (prefixPrice c.cut u c.m)
  have h₁ := hh E (mem_slice.mp (c.source_subset τ he)).2
  have h₂ := hh _ (c.repr_rank τ)
  rw [sum_prefixPrice c.cut u E] at h₁
  rw [sum_prefixPrice c.cut u (c.repr τ)] at h₂
  simp_rw [c.counts τ E he] at h₁
  dsimp only
  rw [rowScore_div, rowScore_div, rowScore, rowScore]
  unfold priceDeviation
  exact congrArg (· / S) (add_right_cancel (h₁.symm.trans h₂))

/-- Integer infeasibility produces a single normalized price vector. Both
the total probability estimate and the low-score estimate use this vector. -/
theorem price_envelope [Nonempty T] (ho : b.Ordinary) (bands : c.Bands V)
    (heb : EhrhardBorell (Fin b.t) (stdGaussian V) normalCDF) :
    ∃ (p : Prices b) (u : Q → ℝ) (σ S : ℝ), (∀ q, 0 ≤ u q) ∧ 0 ≤ σ ∧ 0 < S ∧
      p.σ = σ / S ∧ p.r = prefixPrice c.cut u c.m / S ∧
      p.w = (fun i => priceDeviation c.cut u c.m i / S) ∧
      p.Covers (c.cost u σ S + p.σ * c.rewardError) (c.discarded + 2 * c.ε) := by
  have ht := b.ht
  have hk := b.hk
  have ht' : 0 < b.t := by omega
  have hN : b.coreSize + 1 = b.k * b.t :=
    Nat.sub_add_cancel (Nat.mul_pos (by omega) ht')
  obtain ⟨u, σ, S, hu, hσ, hS, hn, hprice⟩ := normalized_integer_separation ht'
    hN c.middle c.repr c.repr_rank c.cut c.reward c.capacity c.offset c.loss
    c.ρ c.R c.B c.cut_bounds c.buffer c.resources c.rewards (c.infeasible ho bands heb)
  have hsorted : Antitone (fun i => priceDeviation c.cut u c.m i / S) :=
    fun _ _ hij => div_le_div_of_nonneg_right
      (sub_le_sub (prefixPrice_antitone hu hij) le_rfl) hS.le
  let p : Prices b := ⟨_, _, _, hsorted, hn⟩
  refine ⟨p, u, σ, S, hu, hσ, hS, rfl, rfl, rfl, ?_⟩
  apply p.covers_of_groups _ c.source_subset c.disjoint c.omitted
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) c.εpos.le) _ c.dominates
  intro τ E he
  let α := centralDensity b.F (c.target τ) c.a c.M (c.rank τ)
  have hlow : 0 < α - 2 * c.ε := sub_pos.mpr (c.good τ)
  have hhigh : α - 2 * c.ε < 1 := by
    have hα : α ≤ 1 := centralDensity_le_one ..
    linarith [c.εpos]
  have hz := normalCDF_quantile hlow hhigh
  have h1 : p.score E = p.score (c.repr τ) := c.score_constant τ he u S
  have h2 : p.σ * c.reward τ < p.score (c.repr τ) + c.cost u σ S := hprice τ
  have h3 : p.σ * normalQuantile (α - 2 * c.ε) ≤ p.σ * (c.reward τ + c.rewardError) :=
    mul_le_mul_of_nonneg_left (c.reward_lower τ) p.normalized.gaussian_nonneg
  apply sub_le_iff_le_add.mp
  rw [← hz]
  apply success_lower p.normalized.gaussian_nonneg
  linarith

/-- All price deviations in an interval without cuts vanish. -/
theorem vanishes_between {i j : ℕ} (hm : i ≤ c.m) (hm' : c.m ≤ j)
    (h : ∀ q, c.cut q ≤ i ∨ j < c.cut q) (u : Q → ℝ) {v : ℕ}
    (hv : i ≤ v) (hv' : v ≤ j) : priceDeviation c.cut u c.m v = 0 := by
  unfold priceDeviation
  apply sub_eq_zero.mpr
  unfold prefixPrice
  apply sum_congr rfl
  intro q _
  rcases h q with hq | hq
  · simp [not_lt.mpr (hq.trans hv), not_lt.mpr (hq.trans hm)]
  · simp [hv'.trans_lt hq, hm'.trans_lt hq]

end Fibers

end

end LargeKT
