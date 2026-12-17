module

public import FixT.RateSquare
public import FixT.Rate

/-! Rate criteria applied to the actual coordinate sections. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Table
noncomputable section
variable {s i : ℕ} {V : Edge} {T : Table} {θ ξ ζ Δ : ℝ}

def midOne (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  bern (p (s+1)) (V.erase i) (T.oneMid i)

theorem middle_split (hs : 3 ≤ s) (hi : i ∈ V) (T : Table) :
    prob (s+1) V T.middleRow - p (s+1) * T.midOne s V i =
      q (s+1)*bern (p (s+1)) (V.erase i) T.mid := by
  have hq : q (s+1) = 1-p (s+1) := by linarith [(probs (show 3 ≤ s+1 by omega)).2.2]
  change bern (p (s+1)) V T.mid - _ = _
  conv_lhs => lhs; rw [← insert_erase hi,bern_insert (notMem_erase i V)]
  rw [bern_add,bern_mul,bern_mul,hq]
  exact add_sub_cancel_right ..

theorem midOne_bounds (hs : 3 ≤ s) (ht : Standard (s+1) V T) (hi : i ∈ V) :
    0 ≤ T.midOne s V i ∧ T.midOne s V i ≤ T.deficit s V i := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  rw [← deficit_mean hi]
  exact ⟨(bern_const ..).ge.trans (bern_le hz.le hz'.le fun _ _ => flag_nonneg _),
    bern_le hz.le hz'.le fun _ ha => (majorant_point hs ht hi (le_refl 1) ha).1⟩

theorem Up.positive_rate (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Up V i) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hx : ξ ≤ 1) (hδ : 0 ≤ Δ) (hΔ : p s^2*(1+p s) ≤ 16*(1-ξ)*Δ) :
    let B := rateFactor s θ
    let d := T.deficit s V i
    let a := prob (s+1) V T.middleRow
    let b := T.midOne s V i
    0 ≤ T.rate s V θ i ∧
    (ξ-(1+Cube.midpoint (p s))*B*d)*(a-p (s+1)*b) - Δ*(1+odds s)*(d-b) -
      Δ*B^2*b ≤ T.rate s V θ i := by
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  have hq := (probs (by omega : 3 ≤ s+1)).2.1
  let z := p (s+1)
  let W := V.erase i
  let B := rateFactor s θ
  let L := T.majorant s i θ
  have h₀ := hd.rate_compare hs hu ht hi hθ hθ'
  have h₁ : bern z W L ≤ B*T.deficit s V i := by
    rw [← deficit_mean hi,← bern_mul]
    exact bern_le hz.le hz'.le fun _ ha => (majorant_point hs ht hi hθ' ha).2.2.1
  have h₂ : pair z W L L = (1+odds s)*(T.deficit s V i - T.midOne s V i) +
      B^2*T.midOne s V i := by
    rw [← deficit_mean hi,midOne,pair,← bern_sub,← bern_mul,← bern_mul,← bern_add]
    exact bern_congr fun _ ha => (majorant_point hs ht hi hθ' ha).2.2.2
  have hL : ∀ A ⊆ W, 0 ≤ L A := fun _ ha => (majorant_point hs ht hi hθ' ha).2.1
  have h₃ := rate_pair hs hx hδ hΔ hL T.middleRow
  have h₄ : 0 ≤ 1+Cube.midpoint (p s) :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hg')) (by norm_num))
  have h₅ := (prob_bounds (by omega : 3 ≤ s+1) W T.middleRow).1
  refine ⟨h₀.1,?_⟩
  rw [middle_split hs hi]
  apply le_trans _ h₀.2
  dsimp only at h₃
  rw [h₂] at h₃
  have h₆ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (mul_nonneg h₄ hq.le) h₅)
  dsimp only [B,L,z,W,prob,mid] at h₆ h₃ ⊢
  unfold mid
  linarith only [h₆,h₃]

theorem Up.rate_floor (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Up V i) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1) (hζ : 0 < ζ)
    (hδ : 0 ≤ Δ) (hΔ : p s^2*(1+p s) ≤ 16*(1-ξ)*Δ)
    (hc : RateCriteria ((1+Cube.midpoint (p s))*rateFactor s θ)
      (Δ*(1+odds s)) (Δ*(rateFactor s θ)^2) (p (s+1)) ξ ζ)
    (hw : 0 < Cube.slope (p (s+1)) V (T.J s) i)
    (hj : 0 ≤ T.meanJ s V) {a : ℝ}
    (ha : a ≤ prob (s+1) V T.middleRow) (ha' : a ≤ 1/10) :
    max 0 (ξ*a-ζ*T.deficit s V i) ≤ T.rate s V θ i / Cube.slope (p (s+1)) V (T.J s) i := by
  obtain ⟨h₀,h₁⟩ := hd.positive_rate hs hu ht hi hθ hθ' hx' hδ hΔ
  obtain ⟨hb,hb'⟩ := midOne_bounds hs ht hi
  have hC := odds_pos hs
  have hg := (probs hs).1
  have hg' := sub_nonneg.mpr (conditional_bias hs).2.2.2.2
  have hA : ξ ≤ (1+Cube.midpoint (p s))*rateFactor s θ := by
    apply hx'.trans
    exact one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hg.le hg') (by norm_num)))
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ') hg') hC.le))
  refine rate_lower hc hx hA (by positivity) (by positivity) hζ ha ha' hb hb' ?_
    hw (div_nonneg h₀ hw.le) ?_
  · unfold deficit; linarith
  · rw [mul_div_cancel₀ _ hw.ne']
    exact h₁

end
end FixT.Table
