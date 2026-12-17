module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! A one-dimensional maximum principle for quantiles along the Gaussian heat flow.
The weights satisfy the polygon inequalities. -/

@[expose] public section

open Finset Filter Topology Set

namespace LargeKT.Heat

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

private theorem second_nonpos {f : ℝ → ℝ} {x : ℝ}
    (h : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hm := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [h, hm] with y hy hy'
    exact le_antisymm hy hy'
  have h0 := he.deriv.deriv_eq
  simp at h0
  linarith

private theorem time_nonneg {f : ℝ → ℝ} {s d : ℝ} (hs : 0 < s)
    (h : ∀ t ∈ Icc (0:ℝ) s, f t ≤ f s) (hd : HasDerivAt f d s) : 0 ≤ d := by
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  apply ge_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h _ ⟨ht.1.le, ht.2.le⟩)) (sub_nonpos.mpr ht.2.le)

private theorem balanced_direction (hw : ∀ i, 0 < w i)
    (hbal : ∀ i, 2*w i ≤ ∑ j, w j) (b : ι → ℝ)
    (h : ∀ v : ι → ℝ, (∑ i, w i * v i) = 0 → ∑ i, w i * b i * (v i)^2 ≤ 0) :
    ∑ i, w i * b i ≤ 0 := by
  classical
  by_cases hn : ∀ i, b i ≤ 0
  · exact sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i).le (hn i))
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  let W := ∑ j ∈ univ.erase i, w j
  have hl : w i ≤ W := by
    unfold W
    rw [sum_erase_eq_sub (mem_univ _)]
    linarith [hbal i]
  let v (j : ι) := if j = i then -(W / w i) else 1
  have hv (j) (hj : j ∈ univ.erase i) : v j = 1 := by simp [v, (mem_erase.mp hj).1]
  have hz : ∑ j, w j * v j = 0 := by
    rw [← sum_erase_add _ _ (mem_univ i), sum_congr rfl (g := w)
      (fun j hj => by rw [hv j hj, mul_one])]
    change W + w i * v i = 0
    rw [show v i = -(W / w i) by simp [v], mul_neg, mul_div_cancel₀ _ (hw _).ne', add_neg_cancel]
  specialize h v hz
  rw [← sum_erase_add _ _ (mem_univ i)] at h ⊢
  apply le_trans _ h
  apply add_le_add
  · exact (sum_congr rfl fun j hj => by rw [hv j hj, one_pow, mul_one]).le
  · have h1 := (one_le_div (hw i)).mpr hl
    apply le_mul_of_one_le_right (mul_pos (hw i) hi).le
    rw [show v i = -(W / w i) by simp [v], neg_sq]
    nlinarith

private theorem spatial_max {f g l : ι → ℝ → ℝ} {x : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2*w i ≤ ∑ j, w j)
    (hx : ∑ i, w i * x i = 0)
    (hmax : ∀ y : ι → ℝ, (∑ i, w i * y i) = 0 → ∑ i, w i * f i (y i) ≤ ∑ i, w i * f i (x i))
    (hf : ∀ i z, HasDerivAt (f i) (g i z) z) (hg : ∀ i z, HasDerivAt (g i) (l i z) z) :
    (∀ i j, g i (x i) = g j (x j)) ∧ (∑ i, w i * l i (x i)) ≤ 0 := by
  classical
  have hdir (v : ι → ℝ) (hv : ∑ i, w i * v i = 0) :
      (∑ i, w i * g i (x i) * v i) = 0 ∧ (∑ i, w i * l i (x i) * (v i)^2) ≤ 0 := by
    let y := fun i t => x i + t * v i
    let S := fun t => ∑ i, w i * f i (y i t)
    let S' := fun t => ∑ i, w i * (g i (y i t) * v i)
    have hy (i t) : HasDerivAt (y i) (v i) t := by
      simpa [y] using (((hasDerivAt_id' t).mul_const (v i)).const_add (x i))
    have hd (t) : HasDerivAt S (S' t) t :=
      HasDerivAt.fun_sum (fun i _ => (HasDerivAt.comp t (hf i _) (hy i t)).const_mul (w i))
    have hd' : HasDerivAt S' (∑ i, w i * ((l i (y i 0) * v i) * v i)) 0 :=
      HasDerivAt.fun_sum (fun i _ => ((HasDerivAt.comp 0 (hg i _) (hy i 0)).mul_const (v i)).const_mul (w i))
    have hM : IsLocalMax S 0 := by
      apply Eventually.of_forall
      intro t
      have hyt : ∑ i, w i * y i t = 0 := by
        simp only [y, mul_add, sum_add_distrib, hx, zero_add]
        simp_rw [mul_left_comm (w _) t, ← mul_sum, hv, mul_zero]
      simpa [S, y] using hmax (fun i => y i t) hyt
    have h₁ := hM.deriv_eq_zero
    have h₂ := second_nonpos hM (hd _).continuousAt
    rw [show deriv S = S' from funext (fun t => (hd t).deriv), hd'.deriv] at h₂
    rw [(hd _).deriv] at h₁
    simpa only [S', y, zero_mul, add_zero, sq, mul_assoc] using And.intro h₁ h₂
  refine ⟨?_, balanced_direction hw hbal (fun i => l i (x i)) (fun v hv => (hdir v hv).2)⟩
  intro i j
  let v := fun z => (if z = i then (w i)⁻¹ else 0) - (if z = j then (w j)⁻¹ else 0)
  have h (b : ι → ℝ) : ∑ z, w z * b z * v z = b i - b j := by
    simp only [v, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [(hw i).ne', (hw j).ne']
  have hv : ∑ z, w z * v z = 0 := by simpa using h (fun _ => 1)
  exact sub_eq_zero.mp ((h (fun z => g z (x z))).symm.trans (hdir v hv).1)

/-- A positive spatial maximum cannot appear along the quantile heat equation.
Time is the standard deviation rather than its square. -/
theorem maximum_principle [Nonempty ι] {u g l : ι → ℝ → ℝ → ℝ}
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2*w i ≤ ∑ j, w j)
    (hc : ∀ i, Continuous (fun p : ℝ × ℝ => u i p.1 p.2))
    (hx : ∀ i t, 0 < t → ∀ x, HasDerivAt (u i t) (g i t x) x)
    (hxx : ∀ i t, 0 < t → ∀ x, HasDerivAt (g i t) (l i t x) x)
    (ht : ∀ i t, 0 < t → ∀ x, HasDerivAt (fun s => u i s x)
      (t * (l i t x - u i t x * (g i t x)^2)) t)
    (h0 : ∀ x : ι → ℝ, (∑ i, w i * x i) = 0 → ∑ i, w i * u i 0 (x i) ≤ 0)
    (hout : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ι → ℝ,
      (∃ i, M ≤ |x i|) → ∑ i, w i * u i t (x i) ≤ 0) :
    ∑ i, w i * u i 1 0 ≤ 0 := by
  classical
  by_contra! hpos
  obtain ⟨M, hM, hout⟩ := hout
  let c := (∑ i, w i * u i 1 0) / 2
  have hp : 0 < c := half_pos hpos
  let S := fun t (x : ι → ℝ) => ∑ i, w i * u i t (x i)
  let f := fun p : ℝ × (ι → ℝ) => S p.1 p.2 - c * p.1
  let B := Icc (fun _ : ι => -M) (fun _ => M)
  let K : Set (ℝ × (ι → ℝ)) :=
    (Icc (0:ℝ) 1 ×ˢ B) ∩ {p | (∑ i, w i * p.2 i) = 0}
  have hK : IsCompact K := by
    apply (isCompact_Icc.prod isCompact_Icc).inter_right
    exact isClosed_eq (by fun_prop) continuous_const
  have h₁ : (1, (0 : ι → ℝ)) ∈ K := by
    refine ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨fun _ => neg_nonpos.mpr hM.le, fun _ => hM.le⟩⟩, ?_⟩
    simp
  have hf : Continuous f := by
    apply Continuous.sub _ (by fun_prop)
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((hc i).comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  obtain ⟨⟨t,x⟩, hmem, hmax⟩ := hK.exists_isMaxOn ⟨_, h₁⟩ hf.continuousOn
  obtain ⟨⟨htm, _⟩, hx0⟩ := hmem
  change t ∈ Icc (0:ℝ) 1 at htm
  change ∑ i, w i * x i = 0 at hx0
  have hp' : 0 < S t x - c*t := lt_of_lt_of_le (by
    change 0 < (∑ i, w i * u i 1 0) - c * 1
    unfold c; linarith) (hmax h₁)
  have hglobal (s) (hs : s ∈ Icc (0:ℝ) 1) (y : ι → ℝ) (hy : ∑ i, w i * y i = 0) :
      S s y - c*s ≤ S t x - c*t := by
    by_cases hb : ∃ i, M ≤ |y i|
    · have hh : S s y ≤ 0 := hout s hs y hb
      linarith [mul_nonneg hp.le hs.1]
    · push Not at hb
      have hyb : y ∈ B := ⟨fun i => (abs_lt.mp (hb i)).1.le, fun i => (abs_lt.mp (hb i)).2.le⟩
      exact hmax (show (s,y) ∈ K from ⟨⟨hs, hyb⟩, hy⟩)
  have ht0 : 0 < t := by
    rcases htm.1.eq_or_lt with he | he
    · subst t
      have hh : S 0 x ≤ 0 := h0 _ hx0
      linarith
    · exact he
  have hsp : ∀ y, (∑ i, w i * y i) = 0 → S t y ≤ S t x :=
    fun y hy => by linarith [hglobal t htm y hy]
  obtain ⟨he, hle⟩ := spatial_max hw hbal hx0 hsp
    (fun i => hx i t ht0) (fun i => hxx i t ht0)
  let i₀ : ι := Classical.arbitrary _
  let a := g i₀ t (x i₀)
  let D := ∑ i, w i * (t * (l i t (x i) - u i t (x i) * (g i t (x i))^2))
  have hD : HasDerivAt (fun s => S s x - c*s) (D-c) t := by
    have h' : HasDerivAt (fun s => S s x) D t :=
      HasDerivAt.fun_sum (fun i _ => (ht i t ht0 (x i)).const_mul (w i))
    simpa using! h'.sub ((hasDerivAt_id' t).const_mul c)
  have hge := time_nonneg ht0 (fun s hs => hglobal s ⟨hs.1, hs.2.trans htm.2⟩ x hx0) hD
  have hid : D = t * ((∑ i, w i * l i t (x i)) - S t x * a^2) := by
    unfold D S
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show g i t (x i) = a from he i i₀]
    ring
  have hposS : 0 < S t x := by linarith [mul_pos hp ht0]
  have hneg := mul_nonpos_of_nonneg_of_nonpos ht0.le
    (sub_nonpos.mpr (hle.trans (mul_nonneg hposS.le (sq_nonneg a))))
  linarith

end LargeKT.Heat
