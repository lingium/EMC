module

public import LargeKT.WeakVertex
public import LargeKT.DenseSplit
public import LargeKT.NearStar

/-! Homogeneous dense completion by deletion and bisection. -/

@[expose] public section

open Finset Filter Topology

namespace LargeKT

/-- Both reductions preserve the invariant and strictly decrease the number
of rows. The counting lower bound rules out the bottom of the induction. -/
theorem no_dense_case (s : ℕ) : ¬ Nonempty (DenseCase s) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rintro ⟨b⟩
    by_cases h : ∀ i ∈ b.Q, pointDensity b.Q b.k b.D i ≤ 1/10^30
    · obtain ⟨m, hm, c⟩ := b.split h
      exact ih m hm c
    obtain ⟨v, hv, hmax, hweak⟩ := b.last_weak h
    exact ih (s-1) (Nat.sub_lt b.hs (by decide)) (b.delete hv hmax hweak)

/-- A shifted family on ks vertices whose last link has density at least 1/20
and whose inner defect is sufficiently small contains a perfect matching. -/
theorem dense_completion : DenseCompletion := by
  refine ⟨1 / 10^100, 10^100, by norm_num, ?_⟩
  intro c hk hs
  by_contra! hβ
  let Q := insert c.u c.U
  let D := slice c.n c.k \ c.F
  have hku : 3 ≤ c.k := by omega
  have hsu : 2 ≤ c.s := by omega
  have hU : c.u ∉ c.U := fun h => Nat.lt_irrefl _ (mem_range.mp (c.below h))
  have hu : c.u ∈ Q := mem_insert_self ..
  have hsize : #Q = c.k * c.s := (card_insert_of_notMem hU).trans c.size
  have hq : Q ⊆ range c.n := insert_subset (mem_range.mpr c.top)
    (c.below.trans (range_mono c.top.le))
  have hqu : Q.erase c.u = c.U := erase_insert hU
  have hpt : pointDensity Q c.k D c.u ≤ 19/20 := by
    unfold D
    rw [point_loss hu (by omega) hq, hqu, density, mass, link_restrict_missing (subset_insert ..)]
    have h := c.link
    rw [density, mass, link_restrict_missing c.below] at h
    exact h
  have hinv : 1 / (c.s : ℝ) ≤ 1 / 10^100 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hsmall : density Q c.k D ≤ 1 / 10^90 := by
    have hl := vertex_deletion (by omega) hsu hsize hu D
    rw [hqu] at hl
    have hp : (0 : ℝ) < c.s := Nat.cast_pos.mpr (by omega)
    have h0 : 0 ≤ density c.U c.k D := mass_nonneg ..
    change density c.U c.k D ≤ _ at hβ
    apply (mul_le_mul_iff_right₀ hp).mp
    have ht := (div_le_iff₀ hp).mp hinv
    linarith [mul_le_mul_of_nonneg_left hβ hp.le]
  apply no_dense_case c.s
  refine ⟨⟨c.k, c.n, Q, c.F, hku, by omega, hsize, hq, c.uniform, c.shifted, c.free, ?_, ?_⟩⟩
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
    exact hsmall.trans (by norm_num)
  · intro i hi
    have hmax : i ≤ c.u := by
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact le_of_lt (mem_range.mp (c.below hi))
    have h1 := loss_after_restriction (by omega) (by omega) hsize c.uniform c.shifted hq
      (Subset.refl Q) hi hmax
    have h2 := last_loss_on_full (by omega) (by omega) hsize hq hu c.F
    unfold D at hsmall hpt
    linarith

theorem no_near_clique (b : ℕ → CriticalExample) (hb : ResidualSequence b) :
    ¬ Tendsto (fun j => (b j).cliqueDefect) atTop (𝓝 0) :=
  no_near_clique_of_dense_completion dense_completion b hb

theorem no_near_star (b : ℕ → CriticalExample) (hb : ResidualSequence b) :
    ¬ Tendsto (fun j => (b j).tailDensity) atTop (𝓝 0) :=
  no_near_star_of_dense_completion dense_completion b hb

/-- The remaining endpoint dichotomy, stated on actual families. -/
def EndpointDichotomy : Prop :=
  ∀ b, ResidualSequence b → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (Tendsto (fun j => (b (φ j)).cliqueDefect) atTop (𝓝 0) ∨
     Tendsto (fun j => (b (φ j)).tailDensity) atTop (𝓝 0))

theorem existence_of_dichotomy (h : EndpointDichotomy) : LargeParameterEMC :=
  existence_of_dense_completion_and_dichotomy dense_completion h

end LargeKT
