module

public import FixT.TruncMixedHead

/-! Interpolation in the middle mass and the negative variance.
All comparisons here are strict at both endpoints. -/

@[expose] public section
open Real
namespace FixT.Trunc.Many
noncomputable section

variable {s : ℕ} {g y a n : ℝ}

theorem rad_bounds (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y) (hy' : y ≤ 41/40) :
    31/200 ≤ rad g y ∧ rad g y ≤ 67/100 := by
  unfold rad
  constructor <;> linarith

private theorem cap_chord (hg : 0 < g) (hu : g ≤ 1/7) (ha : a ≤ 1/10)
    (hy : y ≤ 41/40-3/4*a) :
    10*a ≤ 1+(19/20-y)*(3+70*g) := by
  rcases le_total (19/20) y with h|h
  · linarith only [hy,mul_le_mul_of_nonpos_left
      (show 3+70*g ≤ 40/3 by linarith) (sub_nonpos.mpr h)]
  linarith only [ha,mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 3+70*g)]

private theorem last_compare (hs : 7 ≤ s) (hy : 62/100 ≤ y) (hy' : y ≤ 41/40) :
    let P := data s
    let r := rad P.g y
    let w := 41/40-y
    let A := P.phi y r 0 P.n
    let B := P.phi y r (1/10) P.n
    (B+(B-A)*(19/20-y)*(3+70*P.g))*den (H P.g w) <
      (P₀ P.g y+T₀ P.g y*mid)*num (H P.g w) := by
  let t := 19/20-y
  have h₀ : -3/40 ≤ t := by unfold t;linarith
  have h₁ : t ≤ 33/100 := by unfold t;linarith
  have h := (certify_high hs).positive h₀ h₁
  rw [Mix.gapV_identity,Mix.gapV] at h
  rw [show t + 3/40 = 41/40-y by unfold t;ring,show 19/20-t = y by unfold t;ring] at h
  exact sub_pos.mp h

private theorem high_endpoints (hs : 7 ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ 1/10) (hy : 62/100 ≤ y) (hy' : y ≤ 41/40-3/4*a) :
    let P := data s
    let r := rad P.g y
    let D := den (H P.g (41/40-y))
    let N := num (H P.g (41/40-y))
    P.phi y r a 0 * D < (P₀ P.g y + T₀ P.g y*z₀ P.g y)*N ∧
    P.phi y r a P.n * D < (P₀ P.g y + T₀ P.g y*mid)*N := by
  intro P r D N
  have hy₀ : y ≤ 41/40 := by linarith
  have hg : 0 < P.g := g_pos hs
  have hu : P.g ≤ 1/7 := (g_range hs).2
  obtain ⟨hl,hr⟩ := rad_bounds hg hu hy hy₀
  obtain ⟨h₁,h₂,h₃⟩ := base_compare hs hy hy₀
  have hp : 0 < D := den_pos _
  have hb : 0 < P.bi := (show P.bi = _ from mass_factor hs).symm ▸
    inv_pos.mpr (LogComparison.group_pos (by omega : 3 ≤ s)).2
  have hc (n : ℝ) : P.phi y r a n ≤
      P.phi y r 0 n + 10*a*(P.phi y r (1/10) n-P.phi y r 0 n) := by
    have hh := mul_le_mul_of_nonneg_right (P.chord (certify_chord hs) ha ha' hl hr y n) hb.le
    unfold Mix.phi r
    linarith only [hh]
  have h₀ (n : ℝ) (h : P.phi y r (1/10) n ≤ P.phi y r 0 n) :
      P.phi y r a n * D ≤ P.phi y r 0 n * D := by
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact (hc n).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)))
  refine ⟨(h₀ 0 h₁).trans_lt h₂,?_⟩
  rcases le_total (P.phi y r (1/10) P.n) (P.phi y r 0 P.n) with h|h
  · exact (h₀ P.n h).trans_lt h₃
  apply lt_of_le_of_lt _ (last_compare hs hy hy₀)
  apply mul_le_mul_of_nonneg_right _ hp.le
  have hm := mul_le_mul_of_nonneg_right (cap_chord hg hu ha' hy') (sub_nonneg.mpr h)
  apply (hc P.n).trans
  change _ ≤ P.phi y r (1/10) P.n +
    (P.phi y r (1/10) P.n-P.phi y r 0 P.n)*(19/20-y)*(3+70*P.g)
  linarith only [hm]

private theorem high_rational (hs : 7 ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ 1/10) (hy : 62/100 ≤ y) (hy' : y ≤ 41/40-3/4*a)
    (hn : 0 ≤ n) (hn' : n ≤ negMax (p s)) :
    let P := data s
    let r := rad P.g y
    let D := den (H P.g (41/40-y))
    let N := num (H P.g (41/40-y))
    P.phi y r a n * D < (P₀ P.g y + T₀ P.g y*blend P.g y n)*N := by
  intro P r D N
  let t := n/P.n
  have ht : 0 < P.n := by
    change 0 < negMax (p s)
    unfold negMax;linarith [(g_range hs).2]
  have hl : 0 ≤ t := div_nonneg hn ht.le
  have hr : t ≤ 1 := (div_le_one ht).mpr hn'
  have he : P.phi y r a n = (1-t)*P.phi y r a 0 + t*P.phi y r a P.n := by
    have hh : t*P.n = n := div_mul_cancel₀ _ ht.ne'
    unfold Mix.phi Mix.raw
    linear_combination -2 * P.h*P.c*P.L a*P.bi*hh
  obtain ⟨h₁,h₂⟩ := high_endpoints hs ha ha' hy hy'
  change P.phi y r a 0 * D < (P₀ P.g y + T₀ P.g y*z₀ P.g y)*N at h₁
  change P.phi y r a P.n * D < (P₀ P.g y + T₀ P.g y*mid)*N at h₂
  rw [he]
  change _ < (P₀ P.g y + T₀ P.g y*((1-t)*z₀ P.g y+t*mid))*N
  rcases hl.eq_or_lt with h|h
  · rw [← h];simpa
  linarith only [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hr),
    mul_lt_mul_of_pos_left h₂ h]

private theorem plane_pos (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y) (hy' : y ≤ 41/40)
    (hn : 0 ≤ n) (hn' : n ≤ negMax g) :
    0 ≤ P₀ g y + T₀ g y*blend g y n := by
  have hr : 1 ≤ R₀ g y := by linarith only [R_lower hy g,hg]
  have hp : 1 ≤ P₀ g y := by
    linarith only [(p_bounds hg hy).2,pow_le_pow_left₀ zero_le_one hr 2]
  have hT := t_bounds hg hu hy
  have ht : T₀ g y ≤ 1 := by
    unfold T₀
    linarith only [hy',mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hy)]
  have hB : -2/10 ≤ blend g y n := by
    have hh : 0 < negMax g := by unfold negMax;linarith
    have h₀ : 0 ≤ n/negMax g := by positivity
    have h₁ : n/negMax g ≤ 1 := (div_le_one hh).mpr hn'
    unfold blend mid
    linarith only [mul_le_mul_of_nonneg_left (z_bounds hg hu hy (by linarith)).1
      (sub_nonneg.mpr h₁),h₀]
  linarith only [hp,ht,mul_le_mul_of_nonneg_left hB hT]

theorem high_compare (hs : 7 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hy : 62/100 ≤ y) (hy' : y ≤ 41/40-3/4*a) (hn : 0 ≤ n) (hn' : n ≤ negMax (p s)) :
    let g := p s
    (data s).raw y (rad g y) a n < (P₀ g y+T₀ g y*blend g y n)*exp (-(gamma g*y)) := by
  let g := p s
  let z := P₀ g y+T₀ g y*blend g y n
  let w := H g (41/40-y)
  have h₁ := high_rational hs ha ha' hy hy' hn hn'
  change (data s).phi y (rad g y) a n * den w < z * num w at h₁
  rw [Mix.phi,mass_factor hs,gamma_base hs,← div_eq_mul_inv] at h₁
  have hg : 0 < g := (g_range hs).1
  have hu : g ≤ 1/7 := (g_range hs).2
  have hh : y ≤ 41/40 := by linarith
  have hz : 0 ≤ z := plane_pos hg hu hy hh hn hn'
  have hw : w ≤ gamma g*(1-y) := (H_bounds hg hu hy hh).2.2
  have h₂ : (data s).raw y (rad g y) a n / exp (-(gamma g)) < z*exp (gamma g*(1-y)) := by
    apply lt_of_lt_of_le ((lt_div_iff₀ (den_pos _)).mpr h₁)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((exp_ratio w).trans (exp_le_exp.mpr hw)) hz
  rw [div_lt_iff₀ (exp_pos _),mul_assoc,← exp_add,
    show gamma g*(1-y)+ -gamma g = -(gamma g*y) by ring] at h₂
  exact h₂

end
end FixT.Trunc.Many
