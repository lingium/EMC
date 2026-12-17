module

public import FixT.SpreadLimit

/-! The gain left over after clipping the large positive coefficients. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube FixT.Trunc
namespace FixT.Spread
noncomputable section

private theorem point_gain {r c d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hc : c ≤ max (1/4) r) (hc' : c ≤ 64/100) (hd : r ≤ 1/(1+d)) (hd' : 0 ≤ d) :
    c*(1-r) + (1+2*d)*(r*max (r-20/29) 0)/(1-20/29) ≤ (1+3*r^2)/4 := by
  rcases le_total r (20/29) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,mul_zero,zero_div,add_zero]
    apply le_trans (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hr'))
    rw [max_mul_of_nonneg _ _ (sub_nonneg.mpr hr')]
    exact max_le (by nlinarith) (by nlinarith [sq_nonneg (7*r-2)])
  rw [max_eq_left (sub_nonneg.mpr h)]
  have h₁ : d*r ≤ 1-r := by linarith only [(le_div_iff₀ (by positivity : 0 < 1+d)).mp hd]
  have h₂ : c+2*(r-20/29)/(1-20/29) ≤ (9+89*r)/36 := by ring_nf;linarith
  ring_nf at h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hr')]

variable {s : ℕ} {V H : Edge} {T : Table}

theorem uniform_outside (hs : 10 ≤ s) (st : Standard (s+1) V T) {i : ℕ} (hi : i ∈ V) :
    735/1000 * W s T V i^2 ≤ 3/4*(weights T s V (Trunc.unit s) i)^2 := by
  have hs' : 3 ≤ s := by omega
  let u := W s T V i
  let w := Cube.slope (p (s+1)) V (T.J s) i
  let r := Spread.ratio s
  have hh : (r*u)^2 ≤ w^2 := by
    rcases slope_mono hs' st hi with ⟨hw,hcmp,hh⟩|⟨hcmp,hh,hw⟩
    · have h₁ : 0 ≤ r*u := mul_nonneg (ratio_pos hs').le (hw.trans hcmp)
      exact pow_le_pow_left₀ h₁ hh 2
    · change u ≤ w at hcmp
      have h₁ : r*u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (ratio_pos hs').le
        (le_trans hcmp hw)
      exact sq_le_sq.mpr (by rw [abs_of_nonpos h₁,abs_of_nonpos hw]; exact neg_le_neg hh)
  have hp := unit_pos hs'
  have h₂ : w^2 ≤ ((Trunc.unit s)⁻¹*w)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (one_le_inv₀ hp |>.mpr (unit_le hs')))
  have h₃ : 735/1000 ≤ 3/4*r^2 := (ratio_large hs).2.2
  change 735/1000*u^2 ≤ 3/4*((Trunc.unit s)⁻¹*w)^2
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg u),hh,h₂]

theorem tail_gain (hs : 10 ≤ s) (st : Standard (s+1) V T) (hH : H ⊆ V) (hh : #H = s)
    (hm : 1-T.meanJ s V ≤ Trunc.unit s)
    {d S : ℝ} (hd : 0 ≤ d) (hS : 0 ≤ S) (hS' : S ≤ 64/100)
    (hhead : ∀ i ∈ H, 0 ≤ weights T s V (Trunc.unit s) i ∧
      Spread.ratio s*S ≤ max (1/4) (weights T s V (Trunc.unit s) i))
    (htail : ∀ i ∈ V \ H, weights T s V (Trunc.unit s) i ≤ 64/100)
    (hcap : ∀ i ∈ V, weights T s V (Trunc.unit s) i ≤ 1/(1+d)) :
    let w := weights T s V (Trunc.unit s)
    let g := p s
    let y := Trunc.variance g V w
    let L := Trunc.threshold g (20/29) V w
    S*beta s T V H + 735/1000*tau s T V H ≤ (1+3*y)/4 - (1+2*d)*L := by
  intro w g y L
  have hs' : 3 ≤ s := by omega
  let r := Spread.ratio s
  have hg : 0 < g := (probs hs').1
  have hu := unit_pos hs'
  have he : g*(#H:ℝ) = 1 := by
    rw [hh]; exact one_div_mul_cancel (Nat.cast_pos.mpr (by omega : 0 < s)).ne'
  let f := fun i => w i*max (w i-20/29) 0
  have hT : L = g/(1-20/29)*∑ i ∈ H, f i := by
    apply congrArg (g/(1-20/29) * ·)
    symm
    exact sum_subset hH fun i hi hn => by
      have ht : w i ≤ 64/100 := htail i (mem_sdiff.mpr ⟨hi,hn⟩)
      unfold f
      rw [max_eq_right (by linarith : w i-20/29 ≤ 0),mul_zero]
  have hY : y = g*((∑ i ∈ V \ H, w i^2)+(∑ i ∈ H, w i^2)) := by rw [sum_sdiff hH];rfl
  have hr : 0 < r := ratio_pos hs'
  have hr' : r ≤ 1 := ratio_le hs'
  have hpoint (i : ℕ) (hi : i ∈ H) : r*S*(1-w i)+ (1+2*d)*f i/(1-20/29) ≤
        (1+3*w i^2)/4 := by
    have hc := hcap i (hH hi)
    have hw := hc.trans ((div_le_one (by positivity : 0 < 1+d)).mpr (by linarith))
    exact point_gain (hhead i hi).1 hw (hhead i hi).2
      ((mul_le_of_le_one_left hS hr').trans hS') hc hd
  have hb := sum_le_sum (s := H) hpoint
  simp only [div_eq_mul_inv, sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hb
  have h₁ : S*beta s T V H ≤ g*(r*S*(∑ i ∈ H, (1-w i))) := by
    have hl : 0 ≤ ∑ i ∈ H, (1-w i) := sum_nonneg fun i hi => sub_nonneg.mpr
      ((hcap i (hH hi)).trans ((div_le_one (by positivity : 0 < 1+d)).mpr (by linarith)))
    have h₀ : 0 ≤ S*beta s T V H := by
      obtain ⟨hz,hz',_⟩ := conditional_bias hs'
      exact mul_nonneg hS ((bern_const (p (s+1)) (V \ H) 0).ge.trans
        (bern_le hz.le hz'.le (fun A ha => div_nonneg
          ((bern_const (p (s+1)) H 0).ge.trans (bern_le hz.le hz'.le
            (fun D _ => by split;exact le_rfl;exact sub_nonneg.mpr (T.F_bounds (by omega) _).2)))
          (LogComparison.group_pos hs').2.le)))
    have hcoef : 1 ≤ r*(1+g)*retained s := (ratio_large hs).2.1
    have hsum : (1+g)*retained s*beta s T V H ≤ g*Trunc.unit s*(∑ i ∈ H, (1-w i)) :=
      deficit_sum hs' st hH hh hm
    linarith only [mul_le_mul_of_nonneg_right hcoef h₀,
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hr.le hS),
      mul_le_mul_of_nonneg_right (unit_le hs') (show 0 ≤ g*r*S*∑ i ∈ H, (1-w i) by positivity)]
  have h₂ := sum_le_sum (s := V \ H) fun i hi => uniform_outside hs st (mem_sdiff.mp hi).1
  rw [← mul_sum,← mul_sum] at h₂
  have h₃ : 735/1000*tau s T V H ≤ 3/4*g*∑ i ∈ V \ H, w i^2 := by
    rw [tail_identity hs' hH hh]
    unfold g w
    linarith only [mul_le_mul_of_nonneg_left h₂ (probs hs').1.le]
  rw [hT,hY]
  norm_num at hb h₁ ⊢
  ring_nf
  linarith only [h₁,h₃,he,mul_le_mul_of_nonneg_left hb hg.le]

end
end FixT.Spread
