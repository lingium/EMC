module

public import Common.ResourceRounding
public import LargeKT.CriticalLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt

/-!
# Normalization of separating prices

The expression `min (x²) |x|` controls the contribution of one jump to canonical
energy. Taking the larger of the unique positive energy scale and the central
price puts the normalized model on one of two boundaries.
-/

@[expose] public section

open Filter Topology Finset

namespace LargeKT

noncomputable section

def jumpEnergy (x : ℝ) := min (x ^ 2) |x|

@[simp] theorem jumpEnergy_zero : jumpEnergy 0 = 0 := by simp [jumpEnergy]

theorem jumpEnergy_nonneg (x : ℝ) : 0 ≤ jumpEnergy x :=
  le_min (sq_nonneg x) (abs_nonneg x)

theorem jumpEnergy_mono {x y : ℝ} (h : |x| ≤ |y|) : jumpEnergy x ≤ jumpEnergy y :=
  min_le_min (sq_le_sq.mpr h) h

theorem jumpEnergy_strictMono {x y : ℝ} (h : |x| < |y|) : jumpEnergy x < jumpEnergy y :=
  min_lt_min (sq_lt_sq.mpr h) h

/-- `d i` records the price deviation of internal label `i`. -/
def canonicalEnergy (N t : ℕ) (d : ℕ → ℝ) (σ : ℝ) :=
  σ ^ 2 + (∑ i ∈ range N, jumpEnergy (d i)) / (t : ℝ)

def energyAt (N t : ℕ) (d : ℕ → ℝ) (σ S : ℝ) :=
  canonicalEnergy N t (fun i => d i / S) (σ / S)

variable {N t : ℕ} {d : ℕ → ℝ} {σ : ℝ}

theorem energyAt_strictAnti (ht : 0 < t) (hne : σ ≠ 0 ∨ ∃ i < N, d i ≠ 0) :
    StrictAntiOn (energyAt N t d σ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hle (a : ℝ) : |a / y| ≤ |a / x| := by
    rw [abs_div, abs_div, abs_of_pos hx', abs_of_pos hy']
    exact div_le_div_of_nonneg_left (abs_nonneg a) hx' hxy.le
  have hlt (a : ℝ) (ha : a ≠ 0) : |a / y| < |a / x| := by
    rw [abs_div, abs_div, abs_of_pos hx', abs_of_pos hy']
    exact div_lt_div_of_pos_left (abs_pos.mpr ha) hx' hxy
  unfold energyAt canonicalEnergy
  rcases hne with hσ | ⟨i, hi, hdi⟩
  · exact add_lt_add_of_lt_of_le (sq_lt_sq.mpr (hlt σ hσ))
      (div_le_div_of_nonneg_right (sum_le_sum fun j _ => jumpEnergy_mono (hle (d j))) ht'.le)
  · refine add_lt_add_of_le_of_lt (sq_le_sq.mpr (hle σ)) ((div_lt_div_iff_of_pos_right ht').mpr ?_)
    exact sum_lt_sum (fun j _ => jumpEnergy_mono (hle (d j)))
      ⟨i, mem_range.mpr hi, jumpEnergy_strictMono (hlt (d i) hdi)⟩

theorem tendsto_energyAt_zero (N t : ℕ) (d : ℕ → ℝ) (σ : ℝ) :
    Tendsto (energyAt N t d σ) atTop (𝓝 0) := by
  have h (a : ℝ) : Tendsto (fun S : ℝ => a / S) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hj (i : ℕ) (_ : i ∈ range N) :
      Tendsto (fun S => jumpEnergy (d i / S)) atTop (𝓝 0) := by
    simpa [jumpEnergy] using ((h (d i)).pow 2).min (h (d i)).abs
  unfold energyAt canonicalEnergy
  simpa using!
    ((h σ).pow 2).add ((tendsto_finsetSum (range N) hj).div_const (t : ℝ))

private theorem energyAt_large (ht : 0 < t) (hne : σ ≠ 0 ∨ ∃ i < N, d i ≠ 0) :
    ∃ S : ℝ, 0 < S ∧ 1 ≤ energyAt N t d σ S := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht'
  rcases hne with hσ | ⟨i, hi, hdi⟩
  · have hp := abs_pos.mpr hσ
    refine ⟨|σ|, hp, ?_⟩
    unfold energyAt canonicalEnergy
    refine le_add_of_le_of_nonneg ?_
      (div_nonneg (sum_nonneg fun _ _ => jumpEnergy_nonneg _) ht0.le)
    rw [one_le_sq_iff_one_le_abs, abs_div, abs_abs, div_self hp.ne']
  · have hp := abs_pos.mpr hdi
    let S := |d i| / (t : ℝ)
    refine ⟨S, div_pos hp ht0, ?_⟩
    unfold energyAt canonicalEnergy
    refine le_add_of_nonneg_of_le (sq_nonneg _) ((le_div_iff₀ ht0).mpr ?_)
    rw [one_mul]
    have heq : |d i / S| = t := by
      rw [abs_div, abs_of_pos (show 0 < S from div_pos hp ht0)]
      unfold S
      field_simp
    refine le_trans ?_ (single_le_sum (f := fun j => jumpEnergy (d j / S))
      (fun _ _ => jumpEnergy_nonneg _) (mem_range.mpr hi))
    unfold jumpEnergy
    rw [← sq_abs, heq]
    exact le_min (by nlinarith) le_rfl

/-- For nonzero internal data the energy equation has a unique positive solution. -/
theorem existsUnique_energy_scale (ht : 0 < t) (hne : σ ≠ 0 ∨ ∃ i < N, d i ≠ 0) :
    ∃! L : ℝ, 0 < L ∧ energyAt N t d σ L = 1 := by
  obtain ⟨a, ha, hlarge⟩ := energyAt_large ht hne
  obtain ⟨b, hab, hb⟩ := ((eventually_ge_atTop a).and
    ((tendsto_energyAt_zero N t d σ).eventually_lt_const zero_lt_one)).exists
  have hc : ContinuousOn (energyAt N t d σ) (Set.Icc a b) := by
    have hnonzero (s : ℝ) (hs : s ∈ Set.Icc a b) : s ≠ 0 := (ha.trans_le hs.1).ne'
    unfold energyAt canonicalEnergy jumpEnergy
    have hdiv (z : ℝ) : ContinuousOn (fun s => z / s) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id hnonzero
    exact ((hdiv σ).pow 2).add ((continuousOn_finsetSum (range N)
      (fun i _ => ((hdiv (d i)).pow 2).inf (hdiv (d i)).abs)).div_const _)
  obtain ⟨L, hL, hE⟩ := intermediate_value_Icc' hab hc (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨hb.le, hlarge⟩)
  have hp := ha.trans_le hL.1
  refine ⟨L, ⟨hp, hE⟩, ?_⟩
  rintro S ⟨hS, hES⟩
  exact (energyAt_strictAnti ht hne).injOn hS hp (hES.trans hE.symm)


/-- The normalization constraints include a lower bound for jumps at actual labels and the
two boundary cases. -/
structure NormalizedEnergy (N t : ℕ) (d : ℕ → ℝ) (σ r : ℝ) : Prop where
  gaussian_nonneg : 0 ≤ σ
  external_nonneg : 0 ≤ r
  external_le : r ≤ 1
  jump_lower : ∀ i < N, -r ≤ d i
  budget : canonicalEnergy N t d σ ≤ 1
  boundary : r = 1 ∨ canonicalEnergy N t d σ = 1

theorem NormalizedEnergy.gaussian_le {r : ℝ} (h : NormalizedEnergy N t d σ r) : σ ≤ 1 := by
  have hsum : 0 ≤ (∑ i ∈ range N, jumpEnergy (d i)) / (t : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ => jumpEnergy_nonneg _) (Nat.cast_nonneg _)
  have hb := h.budget
  unfold canonicalEnergy at hb
  nlinarith [sq_nonneg (σ - 1)]

/-- Set `L = 0` for zero internal data. Otherwise use the unique energy scale. In both cases
take `S = max c L`. -/
theorem normalize_energy {c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hd : ∀ i < N, -c ≤ d i) (hne : c ≠ 0 ∨ σ ≠ 0 ∨ ∃ i < N, d i ≠ 0) :
    ∃ L S : ℝ, ((L = 0 ∧ σ = 0 ∧ ∀ i < N, d i = 0) ∨ (0 < L ∧ energyAt N t d σ L = 1)) ∧
      S = max c L ∧ 0 < S ∧
      NormalizedEnergy N t (fun i => d i / S) (σ / S) (c / S) := by
  have hnorm (S : ℝ) (hp : 0 < S) (hcs : c ≤ S) (hb : energyAt N t d σ S ≤ 1)
      (hbd : c = S ∨ energyAt N t d σ S = 1) :
      NormalizedEnergy N t (fun i => d i / S) (σ / S) (c / S) := by
    refine ⟨div_nonneg hσ hp.le, div_nonneg hc hp.le, (div_le_one hp).mpr hcs, ?_, hb, ?_⟩
    · intro i hi
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (hd i hi) hp.le
    · exact hbd.imp (fun heq => by rw [heq, div_self hp.ne']) id
  by_cases hn : σ ≠ 0 ∨ ∃ i < N, d i ≠ 0
  · obtain ⟨L, ⟨hL, hE⟩, _⟩ := existsUnique_energy_scale ht hn
    have hp : 0 < max c L := hL.trans_le (le_max_right _ _)
    refine ⟨L, max c L, .inr ⟨hL, hE⟩, rfl, hp, hnorm _ hp (le_max_left _ _) ?_ ?_⟩
    · have h := (energyAt_strictAnti ht hn).antitoneOn hL hp (le_max_right c L)
      exact h.trans_eq hE
    · rcases le_total c L with h | h
      · exact .inr (by rwa [max_eq_right h])
      · exact .inl (max_eq_left h).symm
  · have hp := hc.lt_of_ne (Ne.symm (hne.resolve_right hn))
    push Not at hn
    obtain ⟨hσ0, hd0⟩ := hn
    refine ⟨0, c, .inl ⟨rfl, hσ0, hd0⟩, (max_eq_left hc).symm, hp, hnorm _ hp le_rfl ?_ (.inl rfl)⟩
    have hsum : ∑ i ∈ range N, jumpEnergy (d i / c) = 0 :=
      sum_eq_zero fun i hi => by simp [hd0 i (mem_range.mp hi)]
    simp [energyAt, canonicalEnergy, hσ0, hsum]

/-- Group intervals of constant price by type `p`. Intervals with zero deviation contribute
no energy. -/
theorem canonicalEnergy_grouped {I : Type*} [Fintype I] [DecidableEq I] (p : ℕ → I)
    (a : I → ℝ) (hd : ∀ i < N, d i = a (p i)) (t : ℕ) (σ : ℝ) :
    canonicalEnergy N t d σ =
      σ ^ 2 + ∑ j with a j ≠ 0, (((range N).filter fun i => p i = j).card : ℝ) /
        t * jumpEnergy (a j) := by
  unfold canonicalEnergy
  rw [sum_filter_of_ne (by intro j _ h he; exact h (by simp [he]))]
  congr 1
  rw [← sum_fiberwise (range N) p (fun i => jumpEnergy (d i)), div_eq_mul_inv, sum_mul]
  refine sum_congr rfl ?_
  intro j _
  have hsum : ∑ i ∈ range N with p i = j, jumpEnergy (d i) =
      ∑ _i ∈ range N with p _i = j, jumpEnergy (a j) := by
    refine sum_congr rfl ?_
    intro i hi
    obtain ⟨hi', hij⟩ := mem_filter.mp hi
    rw [hd i (mem_range.mp hi'), hij]
  rw [hsum, sum_const, nsmul_eq_mul]
  ring


variable {Q T : Type*} [Fintype Q] [Fintype T]

/-- The combined costs of cuts, rounding and rewards in the original separation inequality. -/
def separationCost (t : ℕ) (u δ : Q → ℝ) (σ ρ R B : ℝ) :=
  σ * ρ + (∑ q, u q * δ q) +
    (∑ q, u q) * (2 * (Fintype.card Q + 1 : ℝ) * R / t) +
    σ * ((2 * (Fintype.card Q + 1 : ℝ) * B + 1) / t)

/-- Use the central price at `m` as the reference. -/
def priceDeviation (x : Q → ℕ) (u : Q → ℝ) (m i : ℕ) :=
  prefixPrice x u i - prefixPrice x u m

/-- Subtract the cost of external vertices from the centered internal score. -/
def rowScore (N t : ℕ) (d : ℕ → ℝ) (r : ℝ) (E : Finset ℕ) :=
  (∑ i ∈ range N, d i * ((if i ∈ E then 1 else 0) - 1 / t)) - r * (E \ range N).card

theorem prefixPrice_nonneg {u : Q → ℝ} (hu : ∀ q, 0 ≤ u q) (x : Q → ℕ) (i : ℕ) :
    0 ≤ prefixPrice x u i := by
  exact sum_nonneg fun q _ => by split <;> simp [hu]

theorem priceDeviation_bounds {u : Q → ℝ} (hu : ∀ q, 0 ≤ u q) (x : Q → ℕ) (m i : ℕ) :
    -prefixPrice x u m ≤ priceDeviation x u m i ∧
    (i ≤ m → 0 ≤ priceDeviation x u m i) ∧ (m ≤ i → priceDeviation x u m i ≤ 0) := by
  unfold priceDeviation
  exact ⟨by linarith [prefixPrice_nonneg hu x i],
    fun h => sub_nonneg.mpr (prefixPrice_antitone hu h),
    fun h => sub_nonpos.mpr (prefixPrice_antitone hu h)⟩

theorem rowScore_div (N t : ℕ) (d : ℕ → ℝ) (r S : ℝ) (E : Finset ℕ) :
    rowScore N t (fun i => d i / S) (r / S) E = rowScore N t d r E / S := by
  unfold rowScore
  simp only [div_eq_mul_inv, sub_mul, sum_mul]
  congr 1
  · exact sum_congr rfl (fun _ _ => by ring)
  · ring

/-- Infeasibility of integral selection among the actual finite types gives a nondegenerate
normalized model. The central representative is `m`. Each prefix has positive length and
lies within the clique. The conclusion retains both the source row score and all costs. -/
theorem normalized_integer_separation [Nonempty T] {k m : ℕ} (ht : 0 < t)
    (hN : N + 1 = k * t) (hm : m < N) (E : T → Finset ℕ) (hE : ∀ τ, (E τ).card = k)
    (x : Q → ℕ) (g : T → ℝ) (b c δ : Q → ℝ) (ρ R B : ℝ)
    (hx : ∀ q, 0 < x q ∧ x q ≤ N) (hδ : ∀ q, (x q : ℝ) / t - b q ≤ δ q)
    (ha : ∀ τ q, |((E τ ∩ range (x q)).card : ℝ) - c q| ≤ R)
    (hg : ∀ τ, |g τ| ≤ B)
    (hno : ¬ ∃ f : Fin t → T, (∀ q, ∑ i, ((E (f i) ∩ range (x q)).card : ℝ) ≤ t * b q) ∧
      t * ρ < ∑ i, g (f i)) :
    ∃ (u : Q → ℝ) (σ S : ℝ), (∀ q, 0 ≤ u q) ∧ 0 ≤ σ ∧ 0 < S ∧
      NormalizedEnergy N t (fun i => priceDeviation x u m i / S) (σ / S) (prefixPrice x u m / S) ∧
      ∀ τ, σ / S * g τ <
        rowScore N t (fun i => priceDeviation x u m i / S) (prefixPrice x u m / S) (E τ) +
        (prefixPrice x u m / t + separationCost t u δ σ ρ R B) / S := by
  have hxN : ∀ q, x q ≤ N := fun q => (hx q).2
  obtain ⟨u, σ, hu, hσ, hsep⟩ := integer_prefix_separation ht E x g b c δ ρ R B hxN hδ ha hg hno
  have hn : prefixPrice x u m ≠ 0 ∨ σ ≠ 0 ∨ ∃ i < N, priceDeviation x u m i ≠ 0 := by
    by_contra! h
    obtain ⟨hc0, hσ0, hd0⟩ := h
    have hu0 : ∀ q, u q = 0 := by
      have hsum := hd0 0 (Nat.zero_le m |>.trans_lt hm)
      simp [priceDeviation, hc0] at hsum
      unfold prefixPrice at hsum
      have hx0 (q : Q) := (hx q).1
      simp only [hx0, ↓reduceIte] at hsum
      exact fun q => (sum_eq_zero_iff_of_nonneg (fun i _ => hu i)).mp hsum q (mem_univ _)
    obtain ⟨τ⟩ := ‹Nonempty T›
    simpa [hσ0, prefixPrice, hu0] using hsep τ
  obtain ⟨_, S, _, _, hp, hnorm⟩ := normalize_energy ht (prefixPrice_nonneg hu x m) hσ
    (fun i _ => (priceDeviation_bounds hu x m i).1) hn
  refine ⟨u, σ, S, hu, hσ, hp, hnorm, fun τ => ?_⟩
  have h := hsep τ
  rw [centered_prefixPrice ht hN hxN u (E τ) (hE τ) (prefixPrice x u m)] at h
  rw [rowScore_div, ← add_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hp]
  unfold rowScore priceDeviation separationCost
  linarith


variable {r b L S : ℝ} {x : Q → ℕ} {u : Q → ℝ} {m : ℕ}

/-- If at least `Lt` internal labels have jump magnitude at least `|a|`, then `L ψ(a) ≤ 1`. -/
theorem NormalizedEnergy.window {a : ℝ} {W : Finset ℕ} (h : NormalizedEnergy N t d σ r)
    (ht : 0 < t) (hW : W ⊆ range N) (hsize : L * t ≤ (W.card : ℝ))
    (ha : ∀ i ∈ W, |a| ≤ |d i|) : L * jumpEnergy a ≤ 1 := by
  have hb := h.budget
  unfold canonicalEnergy at hb
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsum : ∑ i ∈ range N, jumpEnergy (d i) ≤ (t : ℝ) :=
    (div_le_one ht').mp (by linarith [sq_nonneg σ])
  have hle : (W.card : ℝ) * jumpEnergy a ≤ (t : ℝ) := by
    calc
      _ = ∑ _i ∈ W, jumpEnergy a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ W, jumpEnergy (d i) := sum_le_sum (fun i hi => jumpEnergy_mono (ha i hi))
      _ ≤ ∑ i ∈ range N, jumpEnergy (d i) :=
        sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => jumpEnergy_nonneg _)
      _ ≤ _ := hsum
  have hl := (mul_le_mul_of_nonneg_right hsize (jumpEnergy_nonneg a)).trans hle
  exact (mul_le_mul_iff_left₀ ht').mp (by linarith)

private theorem short_window_bound {a : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (he : b * jumpEnergy a ≤ 1) : |a| ≤ 1 / b := by
  rcases le_total |a| 1 with h | h
  · exact h.trans ((le_div_iff₀ hb).mpr (by simpa using hb1))
  · have hs : |a| ≤ a ^ 2 := by nlinarith [sq_abs a]
    rw [jumpEnergy, min_eq_right hs] at he
    exact (le_div_iff₀ hb).mpr (by linarith)

private theorem long_window_bound {a : ℝ} (hL : 1 ≤ L)
    (he : L * jumpEnergy a ≤ 1) : |a| ≤ 1 / Real.sqrt L := by
  have hp := zero_lt_one.trans_le hL
  have hψ : jumpEnergy a ≤ 1 / L := (le_div_iff₀ hp).mpr (by linarith)
  rcases min_le_iff.mp hψ with h | h
  · have hs := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_div zero_le_one, Real.sqrt_one] at hs
  · have hs : Real.sqrt L ≤ L := (Real.sqrt_le_iff).mpr ⟨hp.le, by nlinarith⟩
    exact h.trans (one_div_le_one_div_of_le (Real.sqrt_pos_of_pos hp) hs)


/-- Prices in the deleted region equal the sum of all prefix multipliers. -/
theorem normalized_head_price {w : ℕ} (ht : 0 < t) (hS : 0 < S) (hu : ∀ q, 0 ≤ u q)
    (hn : NormalizedEnergy N t (fun i => priceDeviation x u m i / S) (σ / S) (prefixPrice x u m / S))
    (hb : 0 < b) (hb1 : b ≤ 1) (hw : b * t ≤ (w : ℝ)) (hwN : w ≤ N) (hx : ∀ q, w ≤ x q) :
    (∑ q, u q) / S ≤ 1 + 1 / b ∧ ∀ i, priceDeviation x u m i / S ≤ 1 / b := by
  let a := ((∑ q, u q) - prefixPrice x u m) / S
  have hsize : b * t ≤ ((range w).card : ℝ) := by rwa [card_range]
  have ha : |a| ≤ 1 / b := by
    refine short_window_bound hb hb1 (hn.window ht (range_mono hwN) hsize ?_)
    intro i hi
    have hxx : prefixPrice x u i = ∑ q, u q :=
      sum_congr rfl (fun q _ => ite_eq_left ((mem_range.mp hi).trans_le (hx q)))
    rw [priceDeviation, hxx]
  have h := (le_abs_self a).trans ha
  unfold a at h
  constructor
  · rw [sub_div] at h
    linarith [hn.external_le]
  · intro i
    have hprice : prefixPrice x u i ≤ ∑ q, u q := by
      refine sum_le_sum ?_
      intro q _
      split <;> simp [hu]
    exact (div_le_div_of_nonneg_right (sub_le_sub hprice le_rfl) hS.le).trans h

private theorem prefix_price_drop {i j : ℕ} {q : Q} (hu : ∀ p, 0 ≤ u p)
    (hi : i < x q) (hj : x q ≤ j) : u q ≤ prefixPrice x u i - prefixPrice x u j := by
  unfold prefixPrice
  rw [← sum_sub_distrib]
  have hh (p : Q) (_ : p ∈ univ) :
      0 ≤ (if i < x p then u p else 0) - (if j < x p then u p else 0) := by
    by_cases h : j < x p
    · simp [h, (hi.trans_le hj).trans h]
    · simp only [ite_eq_right h, sub_zero]
      split <;> simp [hu]
  simpa [hi, not_lt.mpr hj] using single_le_sum hh (mem_univ q)

/-- The price difference across the entire window outside the central cut controls the
normalized multiplier. -/
theorem normalized_cut_price (ht : 0 < t) (hS : 0 < S) (hu : ∀ q, 0 ≤ u q)
    (hn : NormalizedEnergy N t (fun i => priceDeviation x u m i / S) (σ / S) (prefixPrice x u m / S))
    (hL : 1 ≤ L) {q : Q} (hx : x q ≤ N)
    (hwidth : (x q ≤ m ∧ L * t ≤ (x q : ℝ)) ∨ (m < x q ∧ L * t ≤ (↑(N - x q) : ℝ))) :
    u q / S ≤ 1 / Real.sqrt L := by
  refine (le_abs_self _).trans (long_window_bound hL ?_)
  have hzero : 0 ≤ u q / S := div_nonneg (hu q) hS.le
  rcases hwidth with ⟨hm, hsize⟩ | ⟨hm, hsize⟩
  · refine hn.window ht (range_mono hx) (by rwa [card_range]) ?_
    intro i hi
    exact abs_le_abs_of_nonneg hzero
      (div_le_div_of_nonneg_right (prefix_price_drop hu (mem_range.mp hi) hm) hS.le)
  · have hsub : Ico (x q) N ⊆ range N := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
    refine hn.window ht hsub (by rwa [Nat.card_Ico]) ?_
    intro i hi
    rw [← abs_neg (priceDeviation x u m i / S), ← neg_div, priceDeviation, neg_sub]
    exact abs_le_abs_of_nonneg hzero
      (div_le_div_of_nonneg_right (prefix_price_drop hu hm (mem_Ico.mp hi).1) hS.le)


/-- Pointwise bounds for four error terms. Only `k,t ≥ j^200` is required, with no bound on
the ratio. -/
theorem normalization_error_rates {j k t : ℝ} (hj : 0 < j) (hk : j ^ 200 ≤ k) (ht : j ^ 200 ≤ t) :
    (j ^ 82) ^ 2 / (1 / j ^ 3 * t) ≤ 1 / j ^ 33 ∧
    (j ^ 80) ^ 2 / k ≤ 1 / j ^ 40 ∧
    j ^ 83 * j ^ 82 / (1 / j * t) ≤ 1 / j ^ 34 ∧
    j ^ 32 / Real.sqrt (j ^ 80) = 1 / j ^ 8 := by
  have hk0 : 0 < k := (pow_pos hj _).trans_le hk
  have ht0 : 0 < t := (pow_pos hj _).trans_le ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    exact ht
  · field_simp
    exact hk
  · field_simp
    exact ht
  · rw [show j ^ 80 = (j ^ 40) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp

/-- A uniform upper bound for the normalized threshold when all comparison costs are
nonnegative. -/
theorem normalized_cost_bound {δ : Q → ℝ} {ρ R B ℓ L₀ : ℝ} (hS : 0 < S)
    (hn : NormalizedEnergy N t (fun i => priceDeviation x u m i / S) (σ / S) (prefixPrice x u m / S))
    (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (hL₀ : 0 ≤ L₀)
    (hhead : (∑ q, u q) / S ≤ 1 + 1 / b)
    (q₁ q₂ : Q) (hcut₁ : u q₁ / S ≤ 1 / Real.sqrt L) (hcut₂ : u q₂ / S ≤ 1 / Real.sqrt L)
    (hδ : (∑ q, u q * δ q) ≤ (∑ q, u q) * ℓ + 100 * L₀ * (u q₁ + u q₂)) :
    (prefixPrice x u m / t + separationCost t u δ σ ρ R B) / S ≤
      ρ + (1 + 1 / b) * ℓ + 200 * L₀ / Real.sqrt L +
      2 * (Fintype.card Q + 1 : ℝ) * (R * (1 + 1 / b) + B) / t + 2 / t := by
  have h0 := mul_le_mul_of_nonneg_right hn.external_le (show 0 ≤ 1 / (t : ℝ) by positivity)
  have h1 := mul_le_mul_of_nonneg_right hn.gaussian_le hρ
  have h2 := div_le_div_of_nonneg_right hδ hS.le
  have h3 := mul_le_mul_of_nonneg_right hhead hℓ
  have h4 := mul_le_mul_of_nonneg_left (add_le_add hcut₁ hcut₂) (show 0 ≤ 100 * L₀ by positivity)
  have h5 := mul_le_mul_of_nonneg_right hhead
    (show 0 ≤ 2 * (Fintype.card Q + 1 : ℝ) * R / t by positivity)
  have h6 := mul_le_mul_of_nonneg_right hn.gaussian_le
    (show 0 ≤ (2 * (Fintype.card Q + 1 : ℝ) * B + 1) / t by positivity)
  unfold separationCost
  simp only [div_eq_mul_inv] at h0 h1 h2 h3 h4 h5 h6 ⊢
  linarith only [h0, h1, h2, h3, h4, h5, h6]


/-- Absorb the fixed rounding and cut costs into `C`. The resulting threshold tends to zero. -/
theorem tendsto_normalization_error {h ρ t : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (ht : ∀ᶠ (j : ℕ) in atTop, (j : ℝ) ^ 200 ≤ t j)
    (hh : ∀ᶠ j in atTop, 0 ≤ h j ∧ h j ≤ C * (ρ j + (1 + (j : ℝ)) / (j : ℝ) ^ 3 +
      (j : ℝ) ^ 32 / Real.sqrt ((j : ℝ) ^ 80) +
      (j : ℝ) ^ 83 * (j : ℝ) ^ 82 / (1 / (j : ℝ) * t j) + 1 / t j)) :
    Tendsto h atTop (𝓝 0) := by
  have hi (n : ℕ) (hn : n ≠ 0) :
      Tendsto (fun j : ℕ => 1 / (j : ℝ) ^ n) atTop (𝓝 0) := by
    simpa [one_div, inv_pow, hn] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow n
  have hlim := ((((hρ.add ((hi 3 (by decide)).add (hi 2 (by decide)))).add
    (hi 8 (by decide))).add (hi 34 (by decide))).add (hi 200 (by decide))).const_mul C
  simp only [add_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hh.mono fun _ hj => hj.1) ?_
  filter_upwards [ht, hh, eventually_gt_atTop 0] with j htj hhj hj
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  obtain ⟨_, _, h34, h8⟩ := normalization_error_rates hj' htj htj
  refine le_trans hhj.2 (mul_le_mul_of_nonneg_left ?_ hC)
  have h3 : (1 + (j : ℝ)) / (j : ℝ) ^ 3 = 1 / (j : ℝ) ^ 3 + 1 / (j : ℝ) ^ 2 := by
    field_simp
  rw [h3, h8]
  exact add_le_add (add_le_add le_rfl h34)
    (one_div_le_one_div_of_le (pow_pos hj' 200) htj)

end

end LargeKT

