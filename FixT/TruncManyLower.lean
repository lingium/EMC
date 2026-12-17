module

public import FixT.TruncTune

/-! Comparison of both logarithmic endpoints for the adaptively chosen bump. -/

@[expose] public section
open Real LargeKT
namespace FixT.Trunc.Many
noncomputable section

variable {g y z h τ n : ℝ}

def cap (g h z : ℝ) := (a0 h (gamma g)+a1 h (gamma g))*z/h

theorem rate_compose (hg : 0 < g) (hu : g ≤ 1/7) (hl : lo ≤ h) (z R : ℝ) :
    rate g h (gamma g) R * cap g h z = z * added g h R := by
  have hp : 0 < h := by unfold lo at hl;linarith
  obtain ⟨hγ,hm⟩ := gamma_range hg hu
  have hh := sub_pos.mpr (gamma_upper hg hm)
  have hd : 0 < a0 h (gamma g)+a1 h (gamma g) := by unfold a0 a1;positivity
  rw [rate,cap,added]
  field_simp
  ring

theorem exp_compose (hl : lo ≤ h) (g y z : ℝ) :
    gamma g*(y+2*z)+cap g h z = gamma g*y + expRate true g h*z := by
  have hp : 0 < h := by unfold lo at hl;linarith
  rw [cap,expRate,a0,a1,ite_eq_left rfl]
  field_simp
  ring

theorem endpoint_bound (hg : 0 < g) (hu : g ≤ 1/7)
    (hy : 62/100 ≤ y) (hy' : y ≤ 1025/1000)
    (hz : 0 ≤ z) (hz' : z ≤ top) (hl : lo ≤ h) (hh : h ≤ hi)
    (he : h = hi ∨ z = top) (j : Bool) :
    P₀ g y + T₀ g y*min z mid ≤ F j g y h z*exp (-(expRate j g h*z)) := by
  rcases he with rfl|rfl
  · exact hi_uniform hg hu hy hy' hz hz' j
  rw [min_eq_right (by norm_num [mid,top] : mid ≤ top),exp_neg,
    ← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact top_uniform hg hu hy hy' hl hh j

theorem tune_slope (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y)
    (hz : 0 ≤ z) (hl : lo ≤ h) (he : h = hi ∨ z = top) :
    Slope g h (gamma g) (R₀ g y+z) 0 := by
  have hR := R_lower hy g
  have hx : 143/100+21/10*g ≤ (1+h)*(R₀ g y+z) := by
    rcases he with rfl|rfl
    · unfold hi;linarith
    have hp : 0 ≤ R₀ g y+top := by unfold top;linarith
    have hh := mul_le_mul_of_nonneg_right hl hp
    unfold lo top at *
    linarith
  exact many_slope hg hu hl (by linarith) hx

theorem product_value (hg : 0 < g) (hu : g ≤ 1/7)
    (hy : 62/100 ≤ y) (hy' : y ≤ 1025/1000)
    (hz : 0 ≤ z) (hz' : z ≤ top) (hl : lo ≤ h) (hh : h ≤ hi)
    (he : h = hi ∨ z = top) (ht : 0 ≤ τ) (ht' : τ ≤ cap g h z) :
    let R := R₀ g y + z
    (P₀ g y + T₀ g y*min z mid)*exp (-(gamma g*y)) ≤
      (floorNum g R y z + rate g h (gamma g) R*τ)*exp (-(gamma g*(y+2*z)+τ)) := by
  intro R
  have hs : Slope g h (gamma g) R 0 := tune_slope hg hu hy hz hl he
  have hr := hs.level
  have hy₀ : 0 ≤ y := by linarith
  have hR₀ : 0 ≤ R := by linarith
  have hn : 0 ≤ floorNum g R y z := by
    have := sub_nonneg.mpr hr
    unfold floorNum;positivity
  refine le_trans ?_ (endpoint_min (c := gamma g*(y+2*z)) ht ht' hn hs.rate_nonneg)
  apply le_min
  · have h₁ := mul_le_mul_of_nonneg_right (endpoint_bound hg hu hy hy' hz hz' hl hh he false)
      (exp_pos (-(gamma g*y))).le
    rw [mul_assoc,← exp_add,show -(expRate false g h*z) + -(gamma g*y) = -(gamma g*(y+2*z))
      by rw [expRate,ite_eq_right (by decide)];ring] at h₁
    exact h₁.trans_eq (by simp [F,R])
  · have h₁ := mul_le_mul_of_nonneg_right (endpoint_bound hg hu hy hy' hz hz' hl hh he true)
      (exp_pos (-(gamma g*y))).le
    rw [mul_assoc,← exp_add,← neg_add,add_comm (expRate true g h*z),← exp_compose hl] at h₁
    rw [rate_compose hg hu hl]
    exact h₁.trans_eq (by simp [F,R])

theorem finite_product {V : Edge} {w : Weights} {s : ℕ} (hs : 7 ≤ s)
    (hy : 62/100 ≤ y) (hy' : y ≤ 1025/1000)
    (hv : variance (p s) V w = y) (hw : ∀ i ∈ V, |w i| ≤ 1)
    (hn : ∀ i ∈ V, -1 ≤ (1+hi)*w i) :
    (P₀ (p s) y + T₀ (p s) y*min (min (lift (p s) hi V w) top) mid) *
        exp (-(gamma (p s)*y)) ≤ moment (p (s+1)) (p s) V w (rad (p s) y) := by
  let g := p s
  obtain ⟨hg,hu⟩ := g_range hs
  obtain ⟨hp,hp',he,_,hgu⟩ := conditional_bias (by omega : 3 ≤ s)
  obtain ⟨h,hl,hh,hz,hd⟩ := tune hg.le hw (hv.le.trans (by linarith : y ≤ 1.025))
  rw [show (0.181:ℝ) = lo by norm_num [lo]] at hl
  rw [show (0.45:ℝ) = hi by norm_num [hi]] at hh hz hd
  rw [show (0.186:ℝ) = top by norm_num [top]] at hz hd
  let z := lift g h V w
  let t := capped h w
  let τ := charge g (gamma g) V w t
  have ht : 0 < h := lt_of_lt_of_le (by norm_num [lo]) hl
  have ht' : ∀ i ∈ V, |t i| ≤ 1 := by
    apply cap_abs
    intro i hi'
    rcases le_total (w i) 0 with ha|ha
    · exact (hn i hi').trans (mul_le_mul_of_nonpos_right (add_le_add le_rfl hh) ha)
    exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)
  have hz₀ : 0 ≤ z := (bump_bounds hg.le ht.le hw (t := t) (fun _ _ => rfl)).1
  have hz₁ : z ≤ top := hz.le.trans (min_le_right ..)
  have hslope := tune_slope hg hu hy hz₀ hl hd
  have hτ : 0 ≤ τ := charge_nonneg hg.le hslope.gamma.1 _ _ _
  have hτ' : τ ≤ cap g h z := charge_upper hslope hw (t := t) (fun _ _ => rfl)
  have h₁ := product_value hg hu hy hy' hz₀ hz₁ hl hh hd hτ hτ'
  have hr : 0 ≤ rad g y := le_trans (by unfold g; positivity) (rad_lower hg hy')
  have hid : target g V w t (rad g y) = R₀ g y + z := by
    rw [target_eq,show variance g V w = y from hv,R₀,add_comm (rad g y) y]
    rfl
  have hsl : Slope g h (gamma g) (target g V w t (rad g y)) 0 := by
    rw [hid]; exact hslope
  have h₂ := product_slope_bound hp.le hp'.le he hgu hsl hw ht' (fun _ _ => rfl) hr
  dsimp only at h₂
  unfold g at hid
  rw [hid,hv,zero_div,zero_mul,sub_zero] at h₂
  rw [← show lift (p s) h V w = min (lift (p s) hi V w) top from hz]
  exact h₁.trans h₂

end
end FixT.Trunc.Many
