module

public import FixT.TruncExponential

/-! Relating clipping to head excess, cubic mass and the continuously tuned cutoff. -/

@[expose] public section

open Finset LargeKT Real
namespace FixT.Trunc
noncomputable section

def negative (g : ℝ) (V : Edge) (w : Weights) :=
  g*∑ i ∈ V, (min (w i) 0)^2

def third (g : ℝ) (V : Edge) (w : Weights) :=
  g*∑ i ∈ V, (max (w i) 0)^3

def threshold (g θ : ℝ) (V : Edge) (w : Weights) :=
  g/(1-θ)*∑ i ∈ V, w i*max (w i-θ) 0

def lift (g h : ℝ) (V : Edge) (w : Weights) := bump g V w (capped h w)

variable {V : Edge} {w : Weights} {g h σ γ : ℝ}

theorem cap_abs (hw : ∀ i ∈ V, -1 ≤ (1+h)*w i) :
    ∀ i ∈ V, |capped h w i| ≤ 1 :=
  fun i hi => abs_le.mpr ⟨le_min (by norm_num) (hw i hi),min_le_left ..⟩

theorem lift_threshold (hh : 0 < h) (g : ℝ) (V : Edge) (w : Weights) :
    lift g h V w = h*(variance g V w - threshold g (1/(1+h)) V w) := by
  have hp : 0 < 1+h := by positivity
  have ht : 0 < 1-1/(1+h) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  rw [lift,bump,variance,threshold,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [increment,capped]
  rcases le_total (1/(1+h)) (w i) with hw|hw
  · have he := (div_le_iff₀ hp).mp hw
    rw [min_eq_left (by linarith : 1 ≤ (1+h)*w i),max_eq_left (sub_nonneg.mpr hw)]
    rw [show 1-1/(1+h) = h/(1+h) by field_simp;ring]
    field_simp
    ring
  have he := (le_div_iff₀ hp).mp hw
  rw [min_eq_right (by linarith : (1+h)*w i ≤ 1),max_eq_right (sub_nonpos.mpr hw)]
  ring

theorem lift_continuous (g : ℝ) (V : Edge) (w : Weights) :
    Continuous (fun h => lift g h V w) := by
  unfold lift bump increment capped
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_const.min ((continuous_const.add continuous_id').mul continuous_const)).sub
      continuous_const)

/-- Either the upper amplification is attained, or the bump is exactly 0.186. -/
theorem tune (hg : 0 ≤ g) (hw : ∀ i ∈ V, |w i| ≤ 1) (hy : variance g V w ≤ 1.025) :
    ∃ h : ℝ, 0.181 ≤ h ∧ h ≤ 0.45 ∧
      lift g h V w = min (lift g 0.45 V w) 0.186 ∧
      (h = 0.45 ∨ lift g h V w = 0.186) := by
  rcases le_total (lift g 0.45 V w) 0.186 with h|h
  · exact ⟨0.45,by norm_num,le_rfl,(min_eq_left h).symm,.inl rfl⟩
  have hl : lift g 0.181 V w ≤ 0.186 := by
    have he : lift g 0.181 V w ≤ 0.181 * variance g V w :=
      (bump_bounds hg (by norm_num) hw (fun _ _ => rfl)).2
    linarith
  obtain ⟨k,hk,hk'⟩ := intermediate_value_Icc (by norm_num : (0.181:ℝ) ≤ 0.45)
    (lift_continuous g V w).continuousOn (show (0.186 : ℝ) ∈ Set.Icc _ _ from ⟨hl,h⟩)
  exact ⟨k,hk.1,hk.2,hk'.trans (min_eq_right h).symm,.inr hk'⟩

private theorem cube_point (hg : 0 ≤ g) (hh : 0 ≤ h) {a b : ℝ} (ha : |a| ≤ 1)
    (hb : b = min 1 ((1+h)*a)) :
    increment g a b ≤ (1+h)*g*(a^2-(max a 0)^3) := by
  unfold increment
  rcases le_total 0 a with hp|hp
  · rw [max_eq_left hp]
    rcases le_total 1 ((1+h)*a) with hx|hx
    · rw [hb,min_eq_left hx]
      linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hg hp)
        (sub_nonneg.mpr (abs_le.mp ha).2))]
    rw [hb,min_eq_right hx]
    linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hg (sq_nonneg a))]
  · rw [max_eq_right hp,hb,min_eq_right (by nlinarith : (1+h)*a ≤ 1)]
    linarith only [mul_nonneg hg (sq_nonneg a)]

theorem lift_cube (hg : 0 ≤ g) (hh : 0 ≤ h) (hw : ∀ i ∈ V, |w i| ≤ 1) :
    lift g h V w ≤ (1+h)*(variance g V w - third g V w) := by
  rw [lift,bump,variance,third,← mul_sub,← sum_sub_distrib,← mul_assoc,mul_sum]
  exact sum_le_sum fun _ hi => cube_point hg hh (hw _ hi) rfl

theorem log_den_cube (hg : 0 ≤ g) (hg' : g ≤ 1/3) (hσ : 2/3 ≤ σ) (hσ' : σ ≤ 1)
    (hw : ∀ i ∈ V, |w i| ≤ 1) :
    log (denom g V w) ≤ negative g V w + tangentA g σ * (variance g V w - negative g V w)
      - tangentB g σ * third g V w := by
  rw [denom,log_prod (fun _ _ => by positivity),variance,negative,third,
    mul_sum,mul_sum,mul_sum,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rcases le_total 0 (w i) with h|h
  · rw [min_eq_right h,max_eq_left h]
    linarith only [log_tangent hg hg' hσ hσ' h (abs_le.mp (hw _ hi)).2]
  rw [min_eq_left h,max_eq_right h]
  linarith only [log_le_sub_one_of_pos (show 0 < 1+g*w i^2 by positivity)]

def capCost (h γ A B z G : ℝ) :=
  (a0 h γ + (1+h)^2*(A-B-γ))*z/h + (1+h)^2*B*((1+h)*G-z)

private theorem cost_point {A B a b : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hγ : log (1+g) ≤ γ*g) (hB : 0 ≤ B) (hA : γ ≤ A-B)
    (hlog : log (1+g*b^2) ≤ g*b^2*(A-B*|b|)) (ha : |a| ≤ 1) (hb' : |b| ≤ 1)
    (hb : b = min 1 ((1+h)*a)) :
    cost g γ a b ≤ capCost h γ A B (increment g a b) (g*(a^2-(max a 0)^3)) := by
  have hγ' : 0 ≤ γ := (by positivity : 0 ≤ 1/(1+g)).trans (gamma_lower hg hγ)
  obtain ⟨hi,_,hi'⟩ := increment_bounds hg.le hh.le ha hb
  have ht : γ*g*(b-a)^2 ≤ a0 h γ * increment g a b / h := by
    rw [le_div_iff₀ hh,a0]
    linarith only [mul_le_mul_of_nonneg_left hi' (mul_nonneg hγ' hh.le)]
  rw [cost,capCost,add_mul,add_div,add_assoc]
  apply add_le_add ht
  rcases le_total 1 ((1+h)*a) with hx|hx
  · rw [show excess g γ b = 0 by rw [hb,min_eq_left hx,excess,one_pow,mul_one,mul_one,
      max_eq_right (sub_nonpos.mpr hγ)]]
    have hm : 0 ≤ A-B-γ := sub_nonneg.mpr hA
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    rw [← mul_assoc]
    exact sub_nonneg.mpr (cube_point hg.le hh.le ha hb)
  have h₁ : excess g γ b ≤ g*b^2*(A-γ-B*|b|) := by
    apply max_le
    · linarith only [hlog]
    · exact mul_nonneg (by positivity) (by linarith only [hA,mul_le_mul_of_nonneg_left hb' hB])
  apply h₁.trans
  have hmax : max a 0 ≤ |a| := max_le (le_abs_self _) (abs_nonneg _)
  have hc : (max a 0)^3 ≤ a^2*|a| := by
    rw [← sq_abs a,← pow_succ]
    exact pow_le_pow_left₀ (le_max_right ..) hmax _
  rw [hb,min_eq_right hx,abs_mul,abs_of_pos (by positivity : 0 < 1+h),increment]
  rw [show g*a*((1+h)*a-a) = h*(g*a^2) by ring, ← mul_assoc,mul_div_assoc, mul_div_cancel_left₀ _ hh.ne']
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ g*(1+h)^3*B by positivity)]

theorem charge_cube (hg : 0 < g) (hg' : g ≤ 1/3) (hh : 0 < h)
    (hγ : log (1+g) ≤ γ*g) (hσ : 2/3 ≤ σ) (hσ' : σ ≤ 1)
    (hB : 0 ≤ tangentB g σ) (hA : γ ≤ tangentA g σ - tangentB g σ)
    (hw : ∀ i ∈ V, |w i| ≤ 1) (ht : ∀ i ∈ V, |capped h w i| ≤ 1) :
    charge g γ V w (capped h w) ≤
      capCost h γ (tangentA g σ) (tangentB g σ) (lift g h V w)
        (variance g V w - third g V w) := by
  have hlog (i) (hi : i ∈ V) := log_tangent hg.le hg' hσ hσ' (abs_nonneg _) (ht i hi)
  simp only [sq_abs] at hlog
  have he := sum_le_sum (s := V) fun i hi =>
    cost_point hg hh hγ hB hA (hlog i hi) (hw i hi) (ht i hi) rfl
  apply he.trans_eq
  unfold capCost lift bump variance third
  simp only [div_eq_mul_inv,sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib]
  ring

end
end FixT.Trunc
