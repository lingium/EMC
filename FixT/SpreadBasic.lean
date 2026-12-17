module

public import FixT.TruncAngleLimit
public import FixT.CapBound

/-! Comparing the two first projections and recording the normalized tail cutoff. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology FixT.Trunc
namespace FixT.Spread
noncomputable section
variable {s i : ℕ} {V : Edge} {T : Table}

def ratio (s : ℕ) := odds s / odds (s+1)
def retained (s : ℕ) := 1-p s*rho s

theorem ratio_pos (hs : 3 ≤ s) : 0 < ratio s :=
  div_pos (odds_pos hs) (odds_pos (by omega))

theorem ratio_le (hs : 3 ≤ s) : ratio s ≤ 1 :=
  (div_le_one (odds_pos (by omega : 3 ≤ s+1))).mpr (odds_strict hs).le

theorem retained_eq (hs : 3 ≤ s) :
    retained s = baseMass s*(1+odds s) := by
  rw [retained,rho,mul_div_cancel₀ _ (probs hs).1.ne'];ring

theorem eps_bound (hs : 3 ≤ s) : p s*rho s ≤ (p s)^2/2 := by
  rcases le_or_gt 7 s with h|h
  · linarith only [mul_le_mul_of_nonneg_left (many_rho h).2 (probs hs).1.le]
  interval_cases s <;> norm_num [p,rho,baseMass,x,odds,q]

theorem tail_cut (hs : 3 ≤ s) : x (s+1) < 64/100 * Trunc.unit s := by
  have hg := (probs hs).1
  have hu : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  unfold Trunc.unit
  linarith only [eps_bound hs,Cap.density_ceiling hs,mul_le_mul_of_nonneg_left hu hg.le,hu,hg]

theorem retained_margin (hs : 3 ≤ s) :
    5/9 < 4*retained s/(7*Trunc.unit s) := by
  have hu : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  rw [lt_div_iff₀ (mul_pos (by norm_num) (unit_pos hs)),Trunc.unit,retained]
  linarith only [eps_bound hs,pow_le_pow_left₀ (probs hs).1.le hu 2]

theorem ratio_lower (hs : 10 ≤ s) :
    1-84/100*(p s)^2 ≤ ratio s := by
  have hs' : 3 ≤ s := by omega
  have hx : 6/10 ≤ x (s+1) := by
    have hh := (LogComparison.parameter_ranges (by omega : 4 ≤ s)).2.2.2
    have hu : p s ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
    rw [show x (s+1) = 1-baseMass s by simp [x,baseMass]]
    unfold Bernstein.bhi at hh
    linarith only [hh,hu,sq_nonneg (p s)]
  have hd : ratio s * x (s+1) = x (s+1) - p s*rho s := by
    have hm := (C_param hs').2
    have hxp : 0 < x (s+1) := by linarith
    have hc := c_pos (by omega : 3 ≤ s+1)
    rw [ratio,show odds (s+1) = x (s+1)/(1-x (s+1)) by rfl,div_div_eq_mul_div,
      div_mul_cancel₀ _ hxp.ne']
    linarith only [hm]
  apply le_of_mul_le_mul_right _ (show 0 < x (s+1) by linarith)
  linarith only [hd,eps_bound hs',mul_le_mul_of_nonneg_right hx (sq_nonneg (p s)),sq_nonneg (p s)]

theorem ratio_large (hs : 10 ≤ s) :
    99/100 ≤ ratio s ∧ 1 ≤ ratio s * (1+p s) * retained s ∧
      735/1000 ≤ 3/4*ratio s^2 := by
  have hs' : 3 ≤ s := by omega
  have hu : p s ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hg := (probs hs').1
  have hp : 99/100 ≤ ratio s := by
    linarith only [pow_le_pow_left₀ hg.le hu 2,ratio_lower hs]
  refine ⟨hp,?_,by linarith only [pow_le_pow_left₀ (by norm_num) hp 2]⟩
  have h₁ : 1-p s/10 ≤ ratio s := by nlinarith [ratio_lower hs]
  have h₂ : 1-p s/10 ≤ retained s := by unfold retained; nlinarith [eps_bound hs']
  have h₃ : 1+p s/2 ≤ ratio s*(1+p s) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1+p s),
      mul_le_mul_of_nonneg_left hu hg.le,hg]
  have hh := mul_le_mul h₃ h₂ (by linarith) (by positivity)
  nlinarith

theorem slope_mono (hs : 3 ≤ s) (h : Standard (s+1) V T) (hi : i ∈ V) :
    let w := Cube.slope (p (s+1)) V (T.J s) i
    let u := Cube.slope (p (s+1)) V (T.tilt (odds (s+1))) i
    (0 ≤ w ∧ w ≤ u ∧ ratio s*u ≤ w) ∨ (u ≤ w ∧ w ≤ ratio s*u ∧ w ≤ 0) := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  let z := p (s+1)
  let k := fun A => flag (T.K A)
  let d := fun A => flag (T.zero A)
  let x := Cube.slope z V k i
  let y := -Cube.slope z V d i
  have hl (r) : Cube.slope z V (T.tilt r) i = x+r*y := by
    have he : diff i (T.tilt r) = fun A => diff i k A - r*diff i d A := by
      funext A
      unfold Table.tilt k d diff
      ring
    rw [Cube.slope,he,bern_sub,bern_mul]
    unfold x y Cube.slope
    ring
  have ha : ratio s * odds (s+1) = odds s :=
    div_mul_cancel₀ _ (odds_pos (by omega : 3 ≤ s+1)).ne'
  dsimp only
  rw [show T.J s = T.tilt (odds s) by rfl,hl,hl]
  change (0 ≤ x + odds s*y ∧ x + odds s*y ≤ x + odds (s+1)*y ∧
    ratio s*(x + odds (s+1)*y) ≤ x + odds s*y) ∨
    (x + odds (s+1)*y ≤ x + odds s*y ∧ x + odds s*y ≤ ratio s*(x + odds (s+1)*y) ∧
      x + odds s*y ≤ 0)
  rcases h.unate i hi with hup|hd
  · have hx : 0 ≤ x :=
      mul_nonneg (sub_nonneg.mpr hz'.le) ((bern_const z (V.erase i) 0).ge.trans
        (bern_le hz.le hz'.le (fun A ha => sub_nonneg.mpr
          (flag_mono (hup A (ha.trans (erase_subset ..))).2))))
    have hy : 0 ≤ y := neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz'.le)
        ((bern_le hz.le hz'.le (fun A ha => sub_nonpos.mpr
          (flag_mono (mt (hup A (ha.trans (erase_subset ..))).1)))).trans (bern_const ..).le))
    exact .inl ⟨add_nonneg hx (mul_nonneg (odds_pos hs).le hy),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (odds_strict hs).le hy),
      by linarith only [mul_le_mul_of_nonneg_right (ratio_le hs) hx,congrArg (· * y) ha]⟩
  · have hx : x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz'.le)
        ((bern_le hz.le hz'.le (fun A ha => sub_nonpos.mpr
          (flag_mono (hd A (ha.trans (erase_subset ..))).2))).trans (bern_const ..).le)
    have hy : y ≤ 0 := neg_nonpos.mpr
      (mul_nonneg (sub_nonneg.mpr hz'.le) ((bern_const z (V.erase i) 0).ge.trans
        (bern_le hz.le hz'.le (fun A ha => sub_nonneg.mpr
          (flag_mono (mt (hd A (ha.trans (erase_subset ..))).1))))))
    exact .inr ⟨add_le_add le_rfl (mul_le_mul_of_nonpos_right (odds_strict hs).le hy),
      by linarith only [mul_le_mul_of_nonpos_right (ratio_le hs) hx,congrArg (· * y) ha],
      add_nonpos hx (mul_nonpos_of_nonneg_of_nonpos (odds_pos hs).le hy)⟩

end
end FixT.Spread
