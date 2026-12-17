module

public import FixT.Transfer
public import FixT.Star

/-! From the finite comparison and the three-valued theorem to exact edge counts. -/

@[expose] public section

open Finset LargeKT Filter Topology

namespace FixT

variable {t d k n : ℕ} {F : Family}

theorem star_tolerance (ht : 3 ≤ t) (hd : 1 ≤ d) (hu : d ≤ t-1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ F : Family, F ⊆ LargeKT.slice (ground t d k) k →
      ¬ HasMatching F t → outside (ground t d k) k t F ≤ ε →
        #F ≤ LargeKT.star (ground t d k) k t := by
  obtain ⟨η,hη,h⟩ := small_star t ht
  have hq : 0 < q t ^ (t-1) := pow_pos (probs ht).2.1 _
  refine ⟨η * (q t ^ (t-1) / 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3, (avoid_limit ht hd (t-1)).eventually_const_lt
    (half_lt_self hq)] with k hk hlim F hf hfree ho
  have hn := ground_ge ht hd k
  have hkt := Nat.mul_pos (show 0 < k by omega) (show 0 < t by omega)
  have hr := rank_bounds (show 2 ≤ k by omega) (show 2 ≤ t by omega)
  apply h k _ hk hn (by unfold ground; omega) F hf hfree
  rw [mass, card_powersetCard, card_sdiff_of_subset (range_mono (by omega)), card_range,
    card_range, div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
  have hc := ho.trans (mul_le_mul_of_nonneg_left hlim.le hη.le)
  unfold outside at hc
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right
    (Nat.cast_pos.mpr (Nat.choose_pos (ground_rank ht hd k)))] at hc
  exact hc

theorem missed_le_exterior (hf : F ⊆ LargeKT.slice n k) (hex : clique k t ≤ #F) :
    missed n k t F ≤ mass (LargeKT.slice n k) (F \ LargeKT.slice (k*t-1) k) := by
  have hg := (sdiff_subset (s := F) (t := LargeKT.slice (k*t-1) k)).trans hf
  rw [missed, mass, inter_eq_right.mpr hg, card_slice]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have h := card_sdiff_add_card_inter (LargeKT.slice (k*t-1) k) F
  have h' := card_sdiff_add_card_inter F (LargeKT.slice (k*t-1) k)
  rw [card_slice, inter_comm] at h
  unfold clique at hex
  omega

theorem local_bound {z : ℝ} {C : ℕ → ℕ} {loss : ℕ → Family → ℝ} {err : Table → ℕ → ℝ}
    (ht : 3 ≤ t) (_hd : 1 ≤ d) (hs : Smoothing t d)
    (hc : ∀ k, C k ≤ bound (ground t d k) k t)
    (hl : Tendsto (fun k => (C k : ℝ) / (ground t d k).choose k) atTop (𝓝 z))
    (gap : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ N, t-1 ≤ N → ∀ T : Table,
      T.Ordered t N → z - δ ≤ T.charge t N d → err T N ≤ ε)
    (tol : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ F : Family,
      F ⊆ LargeKT.slice (ground t d k) k → Shifted F → ¬ HasMatching F t →
      loss k F ≤ ε → #F ≤ C k)
    (transfer : ∀ k m w (a : ℝ), t-1 ≤ m → d ≤ m → Weights (ground t d k) m w →
      Comparison t (ground t d k) k m w a → ∀ F : Family,
      F ⊆ LargeKT.slice (ground t d k) k → C k ≤ #F →
      loss k F ≤ err (table w k (k*t-1) F) (k*t-1) + a) :
    ∀ᶠ k in atTop, EMC (ground t d k) k t := by
  obtain ⟨ε,hε,he⟩ := tol
  obtain ⟨δ,hδ,hgap⟩ := gap (ε/2) (half_pos hε)
  let a := min (ε/2) (δ/2)
  have ha : 0 < a := lt_min (half_pos hε) (half_pos hδ)
  filter_upwards [he, hs a ha, hl.eventually_const_lt (show z - δ/2 < z by linarith),
    eventually_ge_atTop 2] with k hk hcomp hlim hk2
  obtain ⟨m,w,hm,hdm,hw,hc'⟩ := hcomp
  intro F hf hfree
  obtain ⟨G,hg,hfree',hsize,hsh,_⟩ := shifted_saturated_extension hf hfree
  apply hsize.trans
  apply le_trans _ (hc k)
  rcases le_total #G (C k) with h | h
  · exact h
  have hmass : (C k : ℝ) / (ground t d k).choose k ≤ mass (LargeKT.slice (ground t d k) k) G := by
    rw [mass, inter_eq_right.mpr hg, card_slice]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have hN := rank_bounds hk2 (show 2 ≤ t by omega)
  have hnear := hlim.trans_le (hmass.trans (hc'.total hw (N := k*t-1) (d := d) rfl ht hg))
  have hsmall := hgap (k*t-1) (by omega) _ (ordered_table hw hm hg hsh hfree')
    (by linarith only [hnear, show a ≤ δ/2 from min_le_right ..])
  apply hk G hg hsh hfree'
  apply (transfer k m w a hm hdm hw hc' G hg h).trans
  linarith only [hsmall, show a ≤ ε/2 from min_le_left ..]

theorem clique_side (ht : 3 ≤ t) (hd : 1 ≤ d) (h : x t < q t ^ d)
    (he : Extension t) (hs : Smoothing t d) :
    ∀ᶠ k in atTop, EMC (ground t d k) k t := by
  apply local_bound (C := fun k => clique k t) (loss := fun k => missed (ground t d k) k t)
    (err := fun T => T.high t) ht hd hs (fun _ => le_max_left ..) (clique_limit ht hd)
    (he.clique ht h) (clique_tolerance ht hd h)
  intro k m w a _ hdm hw hc F hf hex
  exact (missed_le_exterior hf hex).trans (hc.exterior hw (N := k*t-1) rfl hdm hf)

theorem star_side (ht : 3 ≤ t) (hd : 1 ≤ d) (hu : d ≤ t-1) (h : q t ^ d < x t)
    (he : Extension t) (hs : Smoothing t d) :
    ∀ᶠ k in atTop, EMC (ground t d k) k t := by
  obtain ⟨ε,hε,htol⟩ := star_tolerance ht hd hu
  apply local_bound (C := fun k => LargeKT.star (ground t d k) k t)
    (loss := fun k => outside (ground t d k) k t) (err := fun T => T.avoid t)
    ht hd hs (fun _ => le_max_right ..) (star_limit ht hd) (he.star ht h)
  · exact ⟨ε, hε, htol.mono fun _ hk G hg _ => hk G hg⟩
  · intro k m w a hm _ hw hc F hf _
    exact hc.away hw (d := d) (N := k*t-1) rfl hm hf

theorem strip_of_extension_and_smoothing (ht : 3 ≤ t) (he : Extension t)
    (hs : ∀ d : ℕ, 1 ≤ d → d ≤ t-1 → Smoothing t d) : Strip t := by
  obtain ⟨d,hd,hu,h₀,h₁⟩ := transition ht
  exact strip_of_adjacent ht hd h₀ h₁ (clique_side ht hd h₀ he (hs d hd (by omega)))
    (star_side ht (by omega) hu h₁ he (hs _ (by omega) hu))

end FixT
