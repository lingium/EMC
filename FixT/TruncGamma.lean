module

public import FixT.TruncManyDeficit

/-! Logarithmic slope estimates and a uniform square certificate. -/

@[expose] public section
open Real Set
namespace FixT.Trunc
noncomputable section

def gamma (g : ℝ) := log (1+g)/g
def gammaMin (g : ℝ) := 1-g/2+30/100*g^2
def gammaMax (g : ℝ) := 1-g/2+g^2/3
def ell (g : ℝ) := 1/2-g^2/4

variable {g h X A R : ℝ}

private theorem log_six (hg : 0 ≤ g) :
    g*(1-g/2+g^2/3-g^3/4+g^4/5-g^5/6) ≤ log (1+g) := by
  let f (x : ℝ) := log (1+x)-(x-x^2/2+x^3/3-x^4/4+x^5/5-x^6/6)
  have hd (x) (hx : x ∈ Icc 0 g) : HasDerivAt f (x^6/(1+x)) x := by
    have hp : 0 < 1+x := by linarith [hx.1]
    have h := hasDerivAt_id' x
    have ht := ((((h.sub ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).sub
      ((h.pow 4).div_const 4)).add ((h.pow 5).div_const 5)).sub ((h.pow 6).div_const 6)
    convert ((h.const_add 1).log hp.ne').sub ht using 1
    norm_num
    field_simp
    ring
  have hf := LogComparison.nonneg hd (by simp [f])
    (fun x hx => by have := hx.1; positivity) g ⟨hg,le_rfl⟩
  unfold f at hf
  linarith only [hf]

theorem gamma_bounds (hg : 0 < g) (hu : g ≤ 1/7) :
    gammaMin g ≤ gamma g ∧ gamma g ≤ gammaMax g := by
  unfold gamma gammaMin gammaMax
  rw [le_div_iff₀ hg,div_le_iff₀ hg]
  constructor
  · have hm : 0 ≤ 1/3-g/4+g^2/5-g^3/6-30/100 := by
      linarith only [hu,mul_le_mul_of_nonneg_left hu (sq_nonneg g),sq_nonneg (g-1/7)]
    linarith only [log_six hg.le,mul_nonneg (pow_nonneg hg.le 3) hm]
  · have hh := log_series4 hg.le
    unfold logRatio4 at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hu (pow_nonneg hg.le 4),pow_nonneg hg.le 4]

theorem gamma_refined (hg : 0 < g) :
    g*ell g ≤ 2-3*gamma g+1/(1+g) := by
  let f (x : ℝ) := 2*x-3*log (1+x)+x/(1+x)-x^2/2+x^4/4
  have hd (x) (hx : x ∈ Icc 0 g) : HasDerivAt f ((2+x)*x^4/(1+x)^2) x := by
    have hp : 0 < 1+x := by linarith [hx.1]
    have h := hasDerivAt_id' x
    have hv := h.const_add 1
    have ht := ((((h.const_mul 2).sub ((hv.log hp.ne').const_mul 3)).add
      (h.div hv hp.ne')).sub ((h.pow 2).div_const 2)).add ((h.pow 4).div_const 4)
    convert ht using 1
    norm_num
    field_simp
    ring
  have hf := LogComparison.nonneg hd (by simp [f])
    (fun x hx => by have := hx.1; positivity) g ⟨hg.le,le_rfl⟩
  unfold f at hf
  unfold gamma ell
  apply le_of_mul_le_mul_right _ hg
  rw [add_mul,sub_mul,mul_assoc 3,div_mul_cancel₀ _ hg.ne',one_div (1+g),inv_mul_eq_div]
  linarith only [hf]

theorem gamma_range (hg : 0 < g) (hu : g ≤ 1/7) :
    0 < gamma g ∧ gamma g ≤ (1+1/(1+g))/2 := by
  obtain ⟨hl,hh⟩ := gamma_bounds hg hu
  unfold gammaMin gammaMax at *
  constructor
  · nlinarith
  apply hh.trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg g),sq_nonneg g]

theorem gamma_base {s : ℕ} (hs : 7 ≤ s) : baseMass s = exp (-(gamma (p s))) := by
  rw [(LogComparison.parameter_identities (by omega : 3 ≤ s)).2,exp_neg,gamma,p,
    div_div_eq_mul_div,div_one, mul_comm,exp_nat_mul,exp_log (by positivity : (0:ℝ) < 1+1/s)]

private theorem uniform_square (hg : 0 < g) (hu : g ≤ 1/7) (ha : 234/10000 ≤ A)
    (hx : 143/100+21/10*g ≤ X) :
    0 ≤ ell g*A*(X-2)^2+g*((1-16/10*g)*A+(6/10-g/2)*g)*(X-1)-ell g*g^2 := by
  have hel : 49/100 ≤ ell g := by unfold ell; nlinarith
  have heh : ell g ≤ 1/2 := by unfold ell; nlinarith
  have he := (show 0 ≤ ell g by linarith)
  have hx₁ : 0 ≤ X-1 := by linarith
  have hm := mul_le_mul_of_nonneg_right ha (mul_nonneg he (sq_nonneg (X-2)))
  have hm' := mul_le_mul_of_nonneg_right ha
    (mul_nonneg (mul_nonneg hg.le (show 0 ≤ 1-16/10*g by linarith)) hx₁)
  have hs := mul_nonneg (mul_nonneg he (by norm_num : (0:ℝ) ≤ 234/10000))
    (sq_nonneg (X-2+g))
  have h₁ : 212/10000 ≤ ell g*(234/10000)*(2-g) := by
    linarith only [mul_le_mul hel (show 2-1/7 ≤ 2-g by linarith)
      (by norm_num) he]
  have h₂ : 49/100 ≤ 6/10-g/2-234/10000*(16/10-g/2) := by linarith
  have h₃ : 0 ≤ ell g*(234/10000*(2-g)-g)+g*
      (6/10-g/2-234/10000*(16/10-g/2))*(X-1) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right heh hg.le,
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg hg.le hx₁),mul_le_mul_of_nonneg_left hx hg.le,
      sq_nonneg (g-145/1000),hg,sq_nonneg g]
  have hc : 2*ell g = 1-g^2/2 := by unfold ell;ring
  linarith only [hm,hm',hs,mul_nonneg hg.le h₃,congrArg
    (fun t => t*(234/10000)*g*(X-1)) hc]

private theorem scaled_comparison (hg : 0 < g) (hu : g ≤ 1/7) (ha : 234/10000 ≤ A) (ha' : A ≤ 1)
    (hx : 143/100+21/10*g ≤ X) :
    2*g*(X-1)*(gamma g*A+1-gamma g) ≤
      (2-3*gamma g+1/(1+g))*(A*X^2+g*(2*X-2-g)) := by
  have hp : 0 ≤ A := by linarith
  have ht : 0 ≤ A*X^2+g*(2*X-2-g) :=
    add_nonneg (by positivity) (mul_nonneg hg.le (by linarith))
  have hi := mul_le_mul_of_nonneg_right (gamma_refined hg) ht
  have hh := mul_le_mul_of_nonneg_right (gamma_bounds hg hu).1 (by linarith : 0 ≤ 1-A)
  have hl := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 2*g*(X-1) from mul_nonneg (by positivity) (by linarith))
  have hs := mul_nonneg hg.le (uniform_square hg hu ha hx)
  unfold ell gammaMin at *
  linarith only [hi,hl,hs]

theorem many_slope (hg : 0 < g) (hu : g ≤ 1/7) (hh : 181/1000 ≤ h)
    (hr : 1+g ≤ R) (hx : 143/100+21/10*g ≤ (1+h)*R) :
    Slope g h (gamma g) R 0 := by
  have hp : 0 < h := by linarith
  have ht : 0 < 1+h := by positivity
  let k := 1+h
  let A := (h/k)^2
  have ha : 234/10000 ≤ A := by
    have h₁ : 181/1181 ≤ h/k := (le_div_iff₀ ht).mpr (by linarith)
    exact (show (234:ℝ)/10000 ≤ (181/1181)^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) h₁ 2)
  have ha' : A ≤ 1 := pow_le_one₀ (div_nonneg hp.le ht.le)
    ((div_le_one ht).mpr (by linarith))
  obtain ⟨hγ,hγ'⟩ := gamma_range hg hu
  have hb : 0 < 1-gamma g := sub_pos.mpr (gamma_upper hg hγ')
  have hd : 0 < a0 h (gamma g) + a1 h (gamma g) := by
    unfold a0 a1
    positivity
  refine ⟨hg,by linarith,by rw [gamma,div_mul_cancel₀ _ hg.ne'],hγ',hr,le_rfl,?_⟩
  have hs := scaled_comparison hg hu ha ha' hx
  apply le_of_mul_le_mul_left _ hd
  have he : (a0 h (gamma g)+a1 h (gamma g))*rate g h (gamma g) R =
      h^2*R^2+g*(2*(1+h)*R-2-g) := mul_div_cancel₀ _ hd.ne'
  have hh' := mul_le_mul_of_nonneg_left hs (sq_nonneg (1+h))
  have he' : (1+h)^2*A = h^2 := by unfold A k;field_simp
  have hc := congrArg (fun y => y*(a2 g h (gamma g)-h^2*gamma g)) he
  unfold a0 a1 a2 at hc ⊢
  have hf := congrArg (fun u => u*((2-3*gamma g+1/(1+g))*((1+h)*R)^2-
    2*g*((1+h)*R-1)*gamma g)) he'
  linarith only [hh',hc,hf]

end
end FixT.Trunc
