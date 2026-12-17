module

public import FixT.TruncManyVariance

/-! Uniform reciprocal bound on every positive coefficient in the large range. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section

def priceLoss (g y : ℝ) :=
  let t := (1/6:ℝ)
  let h := 35/100+g/2
  t^2 + t*h*(1-g)/2 + h^2/16 + (3*h^2-2*h*t+t^2)*y

def shortPrice (g y : ℝ) :=
  2*(1-(35/100+g/2))*(1-g^2)-2719/1000*(1-g/2)*priceLoss g y

def deficitMargin (g y : ℝ) :=
  let t := (1/6:ℝ)
  let h := 35/100+g/2
  let z := 1-h
  h*(1+105/100*y)*shortPrice g y-105/100*z*((1-t)^2/2+h*(z+2*t*y))

variable {g y : ℝ}

theorem deficit_margin (hg : 0 ≤ g) (hu : g ≤ 1/7) (hy : 0 ≤ y) (hy' : y ≤ negMax g) :
    0 < deficitMargin g y := by
  have hw : 0 ≤ 1-7*g := by linarith
  have h₀ : 0 < deficitMargin g 0 := by
    rw [show deficitMargin g 0 =
      1468607/2304000000 + 1468607/2304000000*(1-7*g)^4 +
        984736129/2304000000*g*(1-7*g)^3 + 18710214181/2304000000*g^2*(1-7*g)^2 +
        4732598923/92160000*g^3*(1-7*g) + 60242651/562500*g^4 by
      unfold deficitMargin shortPrice priceLoss;ring]
    positivity
  have h₁ : 0 < deficitMargin g (negMax g) := by
    rw [show deficitMargin g (negMax g) =
      90630911/184320000000 + 90630911/184320000000*(1-7*g)^6 +
        15914308593/102400000000*g*(1-7*g)^5 +
        164851965948889/38400000000000*g^2*(1-7*g)^4 +
        275661617384893/5760000000000*g^3*(1-7*g)^3 +
        9943404307243649/38400000000000*g^4*(1-7*g)^2 +
        25477401432389629/38400000000000*g^5*(1-7*g) +
        23735011234984273/38400000000000*g^6 by
      unfold deficitMargin shortPrice priceLoss negMax;ring]
    positivity
  let h := 35/100+g/2
  have ht : 0 ≤ 3*h^2-2*h*(1/6)+(1/6)^2 := by
    linarith only [sq_nonneg (h-1/6),sq_nonneg h]
  have hh : 0 ≤ h := by unfold h;positivity
  have hc : 0 ≤ 1-g/2 := by linarith
  have hn := hy.trans hy'
  have he := endpoints (f := fun y => -deficitMargin g y) hy hy' (by
    have hx : 0 ≤ h*(1-g/2)*(3*h^2-2*h*(1/6)+(1/6)^2)*negMax g*y*(negMax g-y) := by
      have := sub_nonneg.mpr hy'
      positivity
    unfold h at hx
    unfold deficitMargin shortPrice priceLoss
    linarith only [hx])
  exact neg_neg_iff_pos.mp (he.trans_lt (max_lt (neg_neg_of_pos h₀) (neg_neg_of_pos h₁)))

theorem deficit_ratio {s : ℕ} (hs : 7 ≤ s) :
    (1-p s^2)*(1-x s) ≤ unit s*baseMass s ∧
      unit s ≤ 2719/1000*(1-p s/2)*(1-x s) := by
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨_,h₁,_⟩ := many_unit hs
  have hc := c_pos (by omega : 3 ≤ s)
  have he : (1-x s)*(1+odds s) = 1 := by rw [odds];field_simp;ring
  have hm : baseMass s*(1+odds s) = 1-p s*rho s := by
    rw [rho,mul_div_cancel₀ _ hg.ne'];ring
  have hp := (LogComparison.group_pos (by omega : 3 ≤ s)).1
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,mul_assoc,he,hm]
    have h₂ := mul_le_mul_of_nonneg_left (many_rho hs).2 hg.le
    unfold unit
    linarith only [h₂,sq_nonneg (p s),sq_nonneg (p s*rho s)]
  · have hh := (LogComparison.parameter_ranges (by omega : 4 ≤ s)).2.1
    unfold Bernstein.Chi at hh
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc _ (1-x s),he]
    linarith only [hh,hu,sq_nonneg (p s),pow_nonneg hg.le 3,mul_le_mul_of_nonneg_right h₁ hp.le]

def lossRate (g y : ℝ) :=
  degreeCost (1/6) (35/100+g/2) (1-(35/100+g/2)) y

theorem lossRate_pos (hg : 0 ≤ g) (hu : g ≤ 1/7) (hy : 0 ≤ y) :
    0 < lossRate g y := by
  have hz : 0 < 1-(35/100+g/2) := by linarith
  unfold lossRate degreeCost tangentCost
  positivity

theorem price_algebra {m b x U : ℝ} (hg : 0 ≤ g) (hu : g ≤ 1/7)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hm : 0 ≤ m) (hm' : m ≤ 1/4) (hU : U^2 ≤ 1) (hy : 0 ≤ y) :
    let h := 35/100+g/2
    let z := 1-h
    (2*z*b-priceLoss g y)*(U^2*y) ≤ deficitLower (1/6) h z g b x (U^2*y) m := by
  let h := 35/100+g/2
  have hh : 0 ≤ h := by unfold h;positivity
  have hv := mul_nonneg (sq_nonneg U) hy
  have h₂ : fourthFactor g ≤ 1 := max_le (by nlinarith) zero_le_one
  have h₃ := mul_nonneg (show 0 ≤ (1-h)^2 by positivity) (mul_nonneg hb (mul_nonneg hx hg))
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul hm' h₂ (le_max_right ..)
    (by norm_num : (0:ℝ) ≤ 1/4)) (mul_nonneg (sq_nonneg h) hv)
  have h₅ := mul_le_mul_of_nonneg_right hm' (mul_nonneg (mul_nonneg hh (by linarith : 0 ≤ 1-g)) hv)
  have h₆ := mul_le_mul_of_nonneg_right hU
    (mul_nonneg (show 0 ≤ 3*h^2-2*h*(1/6)+(1/6)^2 by nlinarith [sq_nonneg (h-1/6)])
      (mul_nonneg hy hv))
  unfold h at h₃ h₄ h₅ h₆
  unfold deficitLower priceLoss
  linarith only [mul_nonneg hm h₃,h₄,h₅,h₆]

theorem many_cap {s : ℕ} {m w : ℝ} (hs : 7 ≤ s) (hm : 0 ≤ m) (hm' : m ≤ 1/4)
    (hy : 0 ≤ y) (hy' : y ≤ negMax (p s)) (hw : w ≤ unit s)
    (hd : let v := unit s^2*y
      let h := 35/100+p s/2
      let z := 1-h
      deficitLower (1/6) h z (p s) (baseMass s) (x (s+1)) v m ≤
        degreeCost (1/6) h z v * ((1-x s)*(unit s-w))) :
    w / unit s ≤ 1 / (1+105/100*y) := by
  let g := p s
  let h := 35/100+g/2
  let z := 1-h
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨hU,hU',_⟩ := many_unit hs
  have hU₀ : 0 < unit s := by linarith
  have hsq := pow_le_one₀ hU₀.le hU' (n := 2)
  have hsp : 0 < h := by unfold h g;positivity
  have hz : 0 < z := by unfold z h g;linarith
  have hs' : 3 ≤ s := by omega
  have hb := (LogComparison.group_pos hs').2
  have hc := c_pos hs'
  have hx : 0 ≤ x (s+1) := by linarith only [(phase_bounds (by omega : 3 ≤ s+1)).1]
  have he := price_algebra hg.le hu hb.le hx hm hm' hsq hy
  obtain ⟨hr₁,hr₂⟩ := deficit_ratio hs
  have hrate : lossRate g (unit s^2*y) ≤ lossRate g y := by
    change z*(2*tangentCost (1/6) h+z+2*(1/6)*(unit s^2*y)) ≤
      z*(2*tangentCost (1/6) h+z+2*(1/6)*y)
    exact mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_right hsq hy]) hz.le
  have hbnd := mul_le_mul_of_nonneg_right hrate (mul_nonneg hc.le (sub_nonneg.mpr hw))
  have hprice : 0 ≤ priceLoss g y := by
    have hx : 0 ≤ 1-g := by unfold g;linarith
    have hv : 0 ≤ 3*h^2-2*h*(1/6)+(1/6)^2 := by nlinarith [sq_nonneg (h-1/6)]
    unfold priceLoss
    exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
      (div_nonneg (mul_nonneg (by positivity) hx) (by norm_num))) (by positivity)) (mul_nonneg hv hy)
  have h₁ : y * shortPrice g y * unit s ≤ lossRate g y*(unit s-w) := by
    apply le_of_mul_le_mul_left _ hc
    have hl := mul_le_mul_of_nonneg_right hr₁ (mul_nonneg hz.le (mul_nonneg hy hU₀.le))
    have hu' := mul_le_mul_of_nonneg_right hr₂ (mul_nonneg hprice (mul_nonneg hy hU₀.le))
    unfold shortPrice
    dsimp only at he hd
    change (2*z*baseMass s - priceLoss g y)*(unit s^2*y) ≤
      deficitLower (1/6) h z g (baseMass s) (x (s+1)) (unit s^2*y) m at he
    change _ ≤ lossRate g (unit s^2*y) * ((1-x s)*(unit s-w)) at hd
    unfold z h g at *
    linarith only [hl,hu',he,hd,hbnd]
  have h₂ : 105/100 * lossRate g y ≤ (1+105/100*y)*shortPrice g y := by
    have hv := deficit_margin hg.le hu hy hy'
    have ht : h*lossRate g y = z*((1-1/6)^2/2+h*(z+2*(1/6)*y)) := by
      change h*(z*(2*tangentCost (1/6) h+z+2*(1/6)*y)) = _
      unfold tangentCost
      field_simp
      ring
    apply le_of_mul_le_mul_left _ hsp
    unfold deficitMargin at hv
    unfold z h g at *
    linarith only [ht,hv]
  rw [div_le_div_iff₀ hU₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (lossRate_pos hg.le hu hy)
  unfold g at *
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+105/100*y),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hy hU₀.le)]

end
end FixT.Trunc
