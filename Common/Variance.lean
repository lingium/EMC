module

public import Common.Swap

/-! An elementary L² estimate for two disjoint slices, using the local swap
coupling and the adjoint identity instead of a harmonic basis. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q : Edge} {r s d : ℕ} {f : Edge → ℝ}

/-- For successive applications of an operator and its adjoint, the sequence of
squared norms is convex. -/
theorem kernel_convex_step (Q : Edge) (r s : ℕ) (d : ℝ) (f : Edge → ℝ) :
    2 * sqMean (Q.powersetCard r) (kernel Q s d f) ≤ sqMean (Q.powersetCard s) f +
      sqMean (Q.powersetCard s) (kernel Q r d (kernel Q s d f)) := by
  let g := kernel Q s d f
  let u := kernel Q r d g
  change 2 * av (Q.powersetCard r) (fun x => (g x) ^ 2) ≤
    av (Q.powersetCard s) (fun x => (f x) ^ 2) + av (Q.powersetCard s) (fun x => (u x) ^ 2)
  have he : av (Q.powersetCard r) (fun x => (g x) ^ 2) =
      av (Q.powersetCard s) (fun x => f x * u x) := by
    simp_rw [sq]
    exact kernel_adjoint Q r s d f g
  rw [he, ← av_smul, ← av_add]
  apply av_mono
  intro x _
  nlinarith [sq_nonneg (f x - u x)]

/-- A positive gain in squared norm would persist under alternation, contradicting
the uniform bound along swap paths. -/
theorem disjoint_contraction (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s ≤ #Q)
    (hds : d * s ≤ #Q - r) (hdr : d * r ≤ #Q - s)
    (hf : SwapBound Q s f) (h0 : av (Q.powersetCard s) f = 0) :
    sqMean (Q.powersetCard r) (kernel Q s d f) ≤ sqMean (Q.powersetCard s) f := by
  let P := kernel Q s d
  let T := kernel Q r d
  let X := sqMean (Q.powersetCard s)
  let Y := sqMean (Q.powersetCard r)
  let δ := Y (P f) - X f
  by_contra! hinc
  have hδ : 0 < δ := sub_pos.mpr hinc
  have hg : ∀ n : ℕ, ∃ g, SwapBound Q s g ∧ av (Q.powersetCard s) g = 0 ∧
      X f + (n : ℝ) * δ ≤ X g ∧ X g + δ ≤ Y (P g) := by
    intro n
    induction n with
    | zero => exact ⟨f, hf, h0, by simp, by unfold δ; linarith⟩
    | succ n ih =>
      obtain ⟨g, hg, hmean, hx, hy⟩ := ih
      have hstep : 2 * Y (P g) ≤ X g + X (T (P g)) := kernel_convex_step Q r s d g
      have hstep' : 2 * X (T (P g)) ≤ Y (P g) + Y (P (T (P g))) :=
        kernel_convex_step Q s r d (P g)
      refine ⟨T (P g), (hg.kernel hs hds).kernel hr hdr, ?_, ?_, ?_⟩
      · dsimp only [T, P]
        rw [kernel_mean (show s + r ≤ #Q by omega), kernel_mean hrs, hmean, mul_zero, mul_zero]
      · rw [Nat.cast_succ]
        linarith
      · linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((s : ℝ)^2 - X f) / δ)
  obtain ⟨g, hswap, hmean, hx, _⟩ := hg n
  have hu : X g ≤ (s : ℝ)^2 := hswap.bounded hmean (by omega)
  have hgt := (div_lt_iff₀ hδ).mp hn
  linarith

def centered (A B : Family) (E : Edge) : ℝ :=
  (if E ∈ B then 1 else 0) - mass A B

theorem centered_mean {A : Family} (hA : A.Nonempty) (B : Family) :
    av A (centered A B) = 0 := by
  unfold centered
  rw [av_sub, av_indicator, av_const hA, sub_self]

theorem indicator_variance {A : Family} (hA : A.Nonempty) (B : Family) :
    sqMean A (centered A B) = mass A B * (1 - mass A B) := by
  let I := fun E => if E ∈ B then (1 : ℝ) else 0
  have hid : ∀ E, (centered A B E) ^ 2 = (1 - 2 * mass A B) * I E + (mass A B)^2 := by
    intro E
    unfold centered I
    split <;> ring
  unfold sqMean
  simp_rw [hid]
  rw [av_add, av_const hA, av_smul, show av A I = mass A B from av_indicator ..]
  ring

/-- Variance of the conditional missing density on the complementary slice. -/
theorem disjoint_variance (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s ≤ #Q)
    (hds : d * s ≤ #Q - r) (hdr : d * r ≤ #Q - s) (B : Family) :
    av (Q.powersetCard r) (fun E =>
      ((d : ℝ) * (mass ((Q \ E).powersetCard s) B - mass (Q.powersetCard s) B)) ^ 2) ≤
      mass (Q.powersetCard s) B * (1 - mass (Q.powersetCard s) B) := by
  have hn := slice_nonempty (show s ≤ #Q by omega)
  have hswap : SwapBound Q s (centered (Q.powersetCard s) B) := by
    intro E _ i _ j _ _
    unfold centered
    split_ifs <;> linarith
  rw [← indicator_variance hn]
  apply le_trans _ (disjoint_contraction hr hs hrs hds hdr hswap (centered_mean hn B))
  apply le_of_eq
  apply av_congr
  intro E he
  have hc := slice_nonempty (show s ≤ #(Q \ E) by rw [complement_size he]; omega)
  dsimp only [kernel]
  unfold centered
  rw [av_sub, av_indicator, av_const hc]

end

end LargeKT
