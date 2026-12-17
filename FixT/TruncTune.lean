module

public import FixT.TruncInterpolation

/-! Lower bounds on the achieved bump from the two head constraints. -/

@[expose] public section
open Real LargeKT Finset
namespace FixT.Trunc.Many
noncomputable section

def radius (n : ℝ) := 1/(1+105/100*n)

structure Reach (g y n Z : ℝ) : Prop where
  basic : (hi+105/100*(y-n))*n ≤ Z
  head : (1-radius n)*(1-g+(1/(1-20/29)-18/10)*radius n) ≤ 1-g-y+Z/hi
  tail : g ≤ 1/10 → ψ y + 21/10*n*(y-Z/hi) ≤ Z/hi

variable {g y n Z : ℝ}

theorem lift_basic {V : Edge} {w : Weights} (hg : 0 ≤ g)
    (hn : 0 ≤ n) (hn' : n ≤ 1/4) (hw : ∀ i ∈ V, w i ≤ radius n)
    (he : negative g V w = n) :
    (hi+105/100*(variance g V w-n))*n ≤ lift g hi V w := by
  have heq : (hi+105/100*(variance g V w-n))*n =
      ∑ i ∈ V, (hi*g*(min (w i) 0)^2 + 105/100*n*g*(w i^2-(min (w i) 0)^2)) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,variance]
    unfold negative at he
    linarith only [congrArg (fun t => (hi-105/100*n)*t) he]
  rw [heq]
  apply sum_le_sum
  intro i hi'
  unfold increment capped
  rcases le_total (w i) 0 with h|h
  · rw [min_eq_left h,min_eq_right (by unfold hi; linarith : (1+hi)*w i ≤ 1)]; exact le_of_eq (by ring)
  rw [min_eq_right h]
  rcases le_total 1 ((1+hi)*w i) with hl|hl
  · rw [min_eq_left hl]
    have h₁ := (le_div_iff₀ (by positivity : 0 < 1+105/100*n)).mp (hw i hi')
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hg h)]
  rw [min_eq_right hl]
  linarith only [mul_nonneg (show 0 ≤ hi-105/100*n by unfold hi;linarith)
    (mul_nonneg hg (sq_nonneg (w i)))]

theorem Reach.base (H : Reach g y n Z) (hy : 62/100 ≤ y) (hn : 0 ≤ n) (hn' : n ≤ 1/4) :
    64/100*n ≤ Z := by
  apply le_trans _ H.basic
  exact mul_le_mul_of_nonneg_right (by unfold hi;linarith) hn

theorem Reach.first (H : Reach g y n Z) (hu : g ≤ 1/7) (hn : 0 ≤ n) (hn' : n ≤ 1/4) :
    hi*(g+y-1)+64/100*n ≤ Z := by
  have hp : 0 < 1+105/100*n := by positivity
  have hr : 79/100 ≤ radius n := (le_div_iff₀ hp).mpr (by linarith)
  have he : 1-radius n = 105/100 * radius n*n := by rw [radius];field_simp;ring
  have ht := H.head
  rw [he] at ht
  have h₁ : 6/7+142/100*(79/100) ≤ 1-g+(1/(1-20/29)-18/10)*radius n := by
    norm_num
    linarith
  have h₂ := mul_le_mul hr h₁ (by norm_num) (by linarith)
  unfold hi at ht ⊢
  norm_num at ht h₂
  linarith only [ht,mul_le_mul_of_nonneg_right h₂ hn,hn]

theorem Reach.second (H : Reach g y n Z) (hu : g ≤ 1/10) (hy : 62/100 ≤ y)
    (hn : 0 ≤ n) (hn' : n ≤ 1/4) : hi*ψ y+64/100*n ≤ Z := by
  by_contra! h
  have hp : 0 < ψ y := by
    have h₁ := H.base hy hn hn'
    unfold hi at h
    linarith
  have hy' : 68/100 < y := by unfold ψ at hp; linarith
  have h₁ : 26/100*n < hi*ψ y := by
    have h₂ : 26/100 ≤ hi+105/100*(y-n)-64/100 := by unfold hi; linarith
    linarith only [H.basic,h,mul_le_mul_of_nonneg_right h₂ hn]
  have h₃ : 68/100+15/10*n ≤ y-ψ y := by
    unfold hi ψ at *
    linarith only [h₁,hn]
  have ht := H.tail hu
  unfold hi at ht h
  linarith only [ht,h,hn,mul_le_mul_of_nonneg_left h₃ hn,
    mul_le_mul_of_nonneg_left h.le hn,sq_nonneg n]

theorem Reach.adequate (H : Reach g y n Z) (hg : 0 < g) (hu : g ≤ 1/7)
    (hd : g ≤ 1/10 ∨ 1/9 ≤ g) (hy : 62/100 ≤ y) (hn : 0 ≤ n) (hn' : n ≤ 1/4) :
    max 0 (z₀ g y) + 64/100*n ≤ Z := by
  rw [← max_add_add_right]
  apply max_le
  · simpa using H.base hy hn hn'
  have hf := H.first hu hn hn'
  rcases hd with hd|hd
  · have hs := H.second hd hy hn hn'
    have hx := add_le_add
      (mul_le_mul_of_nonneg_left hs (show 0 ≤ 1-7*g by linarith))
      (mul_le_mul_of_nonneg_left hf (show 0 ≤ 7*g by positivity))
    unfold ψ z₀ hi at *
    linarith only [hx,sq_nonneg (360*g-11)]
  · have h₁ := H.base hy hn hn'
    have hm : 0 ≤ 1-(1+21*g)/4 := by linarith
    have hx := add_le_add (mul_le_mul_of_nonneg_left h₁ hm)
      (mul_le_mul_of_nonneg_left hf (show 0 ≤ (1+21*g)/4 by positivity))
    unfold z₀ hi at *
    linarith only [hx,hd,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/9) hd 2]

def blend (g y n : ℝ) := (1-n/negMax g)*z₀ g y + n/negMax g*mid

theorem z_bounds (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y) (hy' : y ≤ 1025/1000) :
    -2/10 ≤ z₀ g y ∧ 49/1000+1125/10000*(1025/1000-y) ≤ mid-z₀ g y := by
  unfold z₀ mid
  constructor
  · linarith only [hy,hu,mul_le_mul_of_nonneg_left hy hg.le,sq_nonneg g]
  linarith only [mul_le_mul_of_nonneg_left hy' hg.le,mul_le_mul_of_nonneg_left hu hg.le,hu,hg]

theorem blend_le (hg : 0 < g) (hu : g ≤ 1/7) (hy : 62/100 ≤ y) (hy' : y ≤ 1025/1000)
    (hn : 0 ≤ n) (hn' : n ≤ negMax g) :
    blend g y n ≤ min (max 0 (z₀ g y)+64/100*n) mid := by
  have h₁ : mid ≤ 64/100*negMax g := by unfold mid negMax;linarith
  have hp : 0 < negMax g := by unfold mid at h₁;linarith
  have h₂ : z₀ g y ≤ mid := by linarith only [(z_bounds hg hu hy hy').2,hy']
  have h₃ : 0 ≤ n/negMax g := by positivity
  have h₄ : n/negMax g ≤ 1 := (div_le_one hp).mpr hn'
  have h₅ : n/negMax g*mid ≤ 64/100*n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h₁ hn]
  unfold blend
  apply le_min
  · exact add_le_add ((mul_le_mul_of_nonneg_left (le_max_right 0 _)
      (sub_nonneg.mpr h₄)).trans (mul_le_of_le_one_left (le_max_left ..) (by linarith))) h₅
  linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₄)]

theorem Reach.blend_le (H : Reach g y n Z) (hg : 0 < g) (hu : g ≤ 1/7)
    (hd : g ≤ 1/10 ∨ 1/9 ≤ g) (hy : 62/100 ≤ y) (hy' : y ≤ 1025/1000)
    (hn : 0 ≤ n) (hn' : n ≤ negMax g) :
    blend g y n ≤ min (min Z top) mid := by
  have hx : n ≤ 1/4 := by unfold negMax at hn';linarith
  have hh := Many.blend_le hg hu hy hy' hn hn'
  exact le_min (le_min ((le_min_iff.mp hh).1.trans (H.adequate hg hu hd hy hn hx))
    ((le_min_iff.mp hh).2.trans (by norm_num [mid,top]))) (le_min_iff.mp hh).2

end
end FixT.Trunc.Many
