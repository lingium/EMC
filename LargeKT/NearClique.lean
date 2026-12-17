module

public import LargeKT.Anchors
public import LargeKT.Endpoints
public import Mathlib.Analysis.Real.Sqrt

/-! Reduction of the near-clique case to homogeneous dense completion. -/

@[expose] public section

open Finset Filter Topology

namespace LargeKT

variable {b : CriticalExample}

theorem Residual.defect_pos (h : Residual b) : 0 < b.cliqueDefect := by
  by_contra! hn
  have hl := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (b.t - 1)) hn
  linarith [h.cliqueLower]

theorem Residual.root_supply (h : Residual b) :
    25 / 16 * b.cliqueDefect ≤ linkDensity b.F (b.k * b.t - 1) b.k := by
  have hnk := rank_bounds b.hk b.ht
  have hN : b.k ≤ b.k * b.t - 1 := by omega
  have he : clique b.k b.t < #b.F := (le_max_left ..).trans_lt b.excess
  have hroot := clique_root_density b.uniform b.shifted (le_trans (by decide : 1 ≤ 2) b.hk) hN
    ((Nat.sub_le ..).trans b.hn) he
  let C : ℝ := clique b.k b.t
  let L := linkDensity b.F (b.k * b.t - 1) b.k
  have hp : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hN)
  have hl : 0 ≤ L := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hratio : 25 * (b.n.choose b.k : ℝ) ≤ 41 * C := by
    unfold C
    exact_mod_cast h.cliqueRatio
  change b.cliqueDefect * C < L * ((b.n.choose b.k : ℝ) - C) at hroot
  apply (mul_le_mul_iff_left₀ hp).mp
  change 25 / 16 * b.cliqueDefect * C ≤ L * C
  linarith [mul_le_mul_of_nonneg_left hratio hl]

private theorem peel_parameters {t q : ℕ} {β : ℝ} (ht : 1000 ≤ t)
    (hb : 1 / 5 < ((t - 1 : ℕ) : ℝ) * β) (hp : 0 < β)
    (hsmall : Real.sqrt β ≤ 1 / 40000) (hq : (q : ℝ) ≤ 6 / 5 * β * t) :
    let d := t - 2 * q - 3
    let a := Real.sqrt β / 200
    1 ≤ d ∧ t ≤ 2 * (t - (q + 1)) ∧
      5000 * a ^ 2 * d + q * (21 / 20 : ℝ) ≤ d * (25 / 16 * β) ∧
      ((q + 1 : ℕ) : ℝ) ≤ a * d * (1600 * Real.sqrt β) := by
  let d := t - 2 * q - 3
  have ht' : (1000 : ℝ) ≤ t := by exact_mod_cast ht
  have hs := Real.sq_sqrt hp.le
  have hβ : β ≤ 1 / 1000 := by nlinarith [Real.sqrt_nonneg β]
  have hq' : 100 * q ≤ t := by
    have h : 100 * (q : ℝ) ≤ t := by
      linarith [mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) t), Nat.cast_nonneg (α := ℝ) t]
    exact_mod_cast h
  have hd : 95 * (t : ℝ) ≤ 100 * d := by
    exact_mod_cast (show 95 * t ≤ 100 * d by unfold d; omega)
  have hd' := mul_le_mul_of_nonneg_right hd hp.le
  have hbt : 1 / 5 < (t : ℝ) * β :=
    hb.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) hp.le)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · change 5000 * (Real.sqrt β / 200)^2 * (d : ℝ) + q * (21 / 20 : ℝ) ≤ d * (25 / 16 * β)
    linarith [congrArg (fun x : ℝ => x * d) hs]
  · rw [Nat.cast_succ]
    change (q : ℝ) + 1 ≤ Real.sqrt β / 200 * d * (1600 * Real.sqrt β)
    linarith [congrArg (fun x : ℝ => x * d) hs]

private theorem root_density_initial {k t u : ℕ} {F : Family} (hs : Shifted F)
    (hku : k ≤ u) (hu : u ≤ k * t - 1) :
    linkDensity F (k * t - 1) k ≤ density (range u) (k - 1) (lastLink F (k * t - 1) k) := by
  have hh := (hs.last (k * t - 1) k).initial ((Nat.sub_le k 1).trans hku) hu
  change mass (slice (k * t - 1) (k - 1)) _ ≤ _ at hh
  have hsub : lastLink F (k * t - 1) k ⊆ slice (k * t - 1) (k - 1) := filter_subset ..
  rwa [mass, inter_eq_right.mpr hsub, card_slice] at hh

private theorem upper_defect_initial {n N u k : ℕ} {F : Family} (hs : Shifted F)
    (hku : k ≤ u) (hu : u ≤ N) (hn : N ≤ n) :
    density (range u) k (slice n k \ F) ≤ defect F N k := by
  have he : density (range N) k (slice n k \ F) = defect F N k := by
    change mass (slice N k) _ = _
    rw [mass, ← inter_sdiff_assoc, inter_eq_left.mpr (slice_mono hn), card_slice, defect]
  rw [← he]
  have h := missing_initial hs hku hu
  have e (v : ℕ) (hv : v ≤ N) :
      density (range v) k (slice n k \ F) = density (range v) k (slice N k \ F) := by
    change mass (slice v k) _ = mass (slice v k) _
    rw [mass, mass, ← inter_sdiff_assoc, ← inter_sdiff_assoc,
      inter_eq_left.mpr (slice_mono (hv.trans hn)), inter_eq_left.mpr (slice_mono hv)]
  rwa [e u hu, e N le_rfl]

/-- The small defect branch was excluded before this step. Select q + 1 roots
and match them to the q peeled vertices and a single vertex outside the clique. -/
theorem dense_obstruction_of_near_clique (h : Residual b)
    (hsmall : Real.sqrt b.cliqueDefect ≤ 1 / 40000) :
    ∃ c : DenseObstruction, c.k = b.k ∧ b.t ≤ 2 * c.s ∧
      c.innerDefect ≤ b.cliqueDefect + 1600 * Real.sqrt b.cliqueDefect := by
  let N := b.k * b.t - 1
  let β := b.cliqueDefect
  have hβ : defect b.F N b.k ≤ 1/100 := by
    change β ≤ 1 / 100
    have hp : 0 < β := h.defect_pos
    change Real.sqrt β ≤ 1 / 40000 at hsmall
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg β]
  obtain ⟨u, hu, hlink, hq⟩ := peel_vertices b.hk b.ht rfl hβ
  let q := N - (u + 1)
  let d := b.t - 2 * q - 3
  let a := Real.sqrt β / 200
  let s := b.t - (q + 1)
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr h.defect_pos) (by norm_num)
  have he : u + (q + 1) = N := by unfold q; omega
  have hlarge := h.large
  have hkt := b.hk
  have hkn := b.hn
  obtain ⟨hd, hs, hsup, hcost⟩ :=
    peel_parameters (q := q) hlarge h.cliqueLower h.defect_pos hsmall hq
  change 1 ≤ d at hd
  change b.t ≤ 2 * s at hs
  have hsum : q + 1 + s = b.t := by unfold s at *; omega
  have hN : N + 1 = b.k * b.t := by unfold N; omega
  have hmul := congrArg (fun x => x * b.k) hsum
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm b.t] at hmul
  have hsize : d * b.k + b.k + q * (b.k - 1) ≤ #(range u) := by
    have hle : d + q + 2 ≤ b.t := by unfold d at *; omega
    have hl := Nat.mul_le_mul_right b.k hle
    have hpos := Nat.le_mul_of_pos_right q (show 0 < b.k by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.mul_comm b.t] at hl
    rw [card_range, Nat.mul_sub, Nat.mul_one]
    omega
  have hku : b.k ≤ u := by rw [card_range] at hsize; omega
  let G := lastLink b.F N b.k
  let Y := slice b.n b.k \ b.F
  let Z := missingLink (range u) b.k b.F u
  have hG : 5000 * a^2 * d + (↑(q + 1 - 1 : ℕ) : ℝ) * (21 / 20) ≤
      d * density (range u) (b.k - 1) G := by
    rw [Nat.add_sub_cancel]
    exact hsup.trans (mul_le_mul_of_nonneg_left (h.root_supply.trans
      (root_density_initial b.shifted hku hu.le)) (Nat.cast_nonneg _))
  obtain ⟨U, hU, hcard, hY, hZ, A, hA, hdis, hrem⟩ := select_blocks (q + 1)
    (by omega : 1 ≤ b.k - 1) (Nat.sub_le ..) hd (by rwa [Nat.add_sub_cancel]) ha hG Y Z
  have had : (0 : ℝ) < a * d := mul_pos ha (Nat.cast_pos.mpr hd)
  have hY' := (mul_le_mul_iff_right₀ had).mp (hY.trans hcost)
  have hZ' := (mul_le_mul_iff_right₀ had).mp (hZ.trans hcost)
  have hout : u < b.n := by omega
  have hUsize : #U + 1 = b.k * s := by
    rw [card_range, Nat.mul_sub, Nat.mul_one] at hcard
    have hpos := Nat.le_mul_of_pos_right (q + 1) (show 0 < b.k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hpos hcard
    rw [Nat.mul_comm]
    omega
  have hlink' : density U (b.k - 1) Z ≤ 19 / 20 := by
    have hzl : density (range u) (b.k - 1) Z < 9 / 10 :=
      protected_link (by omega) hlink
    linarith
  have hf := anchor_obstruction b.hk b.hn rfl b.uniform b.shifted h.maximal h.free
    he hsum hU A hA hdis hrem
  refine ⟨⟨b.k, s, b.n, u, U, b.F, hout, hU, hUsize, b.uniform, b.shifted, hf, hlink'⟩,
    rfl, hs, ?_⟩
  have hyl : density (range u) b.k Y ≤ b.cliqueDefect :=
    upper_defect_initial b.shifted hku hu.le ((Nat.sub_le ..).trans b.hn)
  change density U b.k Y ≤ _
  linarith

/-- Only the fixed link threshold 1/20 is needed for this completion statement. -/
def DenseCompletion : Prop :=
  ∃ (η : ℝ) (K : ℕ), 0 < η ∧ ∀ c : DenseObstruction,
    K ≤ c.k → K ≤ c.s → η < c.innerDefect

theorem no_near_clique_of_dense_completion (hd : DenseCompletion)
    (b : ℕ → CriticalExample) (hb : ResidualSequence b) :
    ¬ Tendsto (fun j => (b j).cliqueDefect) atTop (𝓝 0) := by
  intro h
  obtain ⟨η, K, hη, hd⟩ := hd
  have hs : Tendsto (fun j => Real.sqrt (b j).cliqueDefect) atTop (𝓝 0) := by
    simpa using h.sqrt
  have hlim : Tendsto (fun j => (b j).cliqueDefect + 1600 * Real.sqrt (b j).cliqueDefect)
      atTop (𝓝 0) := by simpa using h.add (hs.const_mul 1600)
  obtain ⟨j, ⟨⟨hk, ht⟩, hsmall⟩, hclose⟩ :=
    ((((hb.escapes.1.eventually (eventually_ge_atTop K)).and
      (hb.escapes.2.eventually (eventually_ge_atTop (2 * K)))).and
      (hs.eventually_lt_const (by norm_num : (0 : ℝ) < 1/40000))).and
      (hlim.eventually_lt_const hη)).exists
  obtain ⟨c, hck, hcs, hc⟩ := dense_obstruction_of_near_clique (hb j).2.2 hsmall.le
  exact (hd c (hck.symm ▸ hk) (by omega)).not_ge (hc.trans hclose.le)

end LargeKT
