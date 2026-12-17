module

public import LargeKT.HeatFlow

/-! The Gaussian quantile transform of the heat equation. -/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace LargeKT.Heat

noncomputable section

def U (f : ℝ → ℝ) (t x : ℝ) := normalQuantile (H f t x)

def Ux (f : ℝ → ℝ) (c R t x : ℝ) := Hx f c R t x / pdf (U f t x)

def Uxx (f : ℝ → ℝ) (c R t x : ℝ) := Hxx f c R t x / pdf (U f t x) +
  U f t x * (Ux f c R t x)^2

variable {f : ℝ → ℝ} {l b t R : ℝ}

theorem inside (hb : ∀ z, f z ∈ Icc (normalCDF l) (normalCDF b)) :
    ∀ z, f z ∈ Ioo (0:ℝ) 1 :=
  fun z => ⟨(cdf_range l).1.trans_le (hb z).1, (hb z).2.trans_lt (cdf_range b).2⟩

theorem heat_bounds (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (normalCDF l) (normalCDF b))
    (t x : ℝ) : H f t x ∈ Icc (normalCDF l) (normalCDF b) := by
  have hint := flow_integrable (f := fun z => f (x + t*z)) (by fun_prop)
    (fun z => inside hb _) γ
  unfold H
  constructor
  · simpa using integral_mono (integrable_const (normalCDF l)) hint (fun z => (hb _).1)
  · simpa using integral_mono hint (integrable_const (normalCDF b)) (fun z => (hb _).2)

theorem heat_range (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (normalCDF l) (normalCDF b))
    (t x : ℝ) : H f t x ∈ Ioo (0:ℝ) 1 :=
  inside (fun z => heat_bounds hf hb t z) x

theorem U_continuous (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (normalCDF l) (normalCDF b)) :
    Continuous (fun p : ℝ × ℝ => U f p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact ContinuousAt.comp (f := fun q : ℝ × ℝ => H f q.1 q.2)
    (quantile_continuous (heat_range hf hb p.1 p.2))
    (flow_continuous hf (inside hb)).continuousAt

theorem U_dx (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (normalCDF l) (normalCDF b))
    (hout : ∀ z, R ≤ |z| → f z = normalCDF l) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (U f t) (Ux f (normalCDF l) R t x) x := by
  unfold Ux
  rw [div_eq_inv_mul]
  exact HasDerivAt.comp x (quantile_deriv (heat_range hf hb t x))
    (flow_dx hf (inside hb) hout ht x)

theorem U_dxx (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (normalCDF l) (normalCDF b))
    (hout : ∀ z, R ≤ |z| → f z = normalCDF l) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (Ux f (normalCDF l) R t) (Uxx f (normalCDF l) R t x) x := by
  have hd := HasDerivAt.comp x (pdf_deriv _) (U_dx hf hb hout ht x)
  have hp := pdf_pos (U f t x)
  have h := (flow_dxx hf (normalCDF l) R ht x).fun_div hd hp.ne'
  convert h using 1
  · rfl
  unfold Uxx Ux
  dsimp only [Function.comp_def]
  field_simp
  ring

theorem U_dt (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (normalCDF l) (normalCDF b))
    (hout : ∀ z, R ≤ |z| → f z = normalCDF l) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => U f s x)
      (t * (Uxx f (normalCDF l) R t x - U f t x * (Ux f (normalCDF l) R t x)^2)) t := by
  rw [Uxx, add_sub_cancel_right, ← mul_div_assoc, div_eq_inv_mul]
  exact HasDerivAt.comp t (quantile_deriv (heat_range hf hb t x))
    (flow_dt hf (inside hb) hout ht x)

theorem normal_tail (l : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∫ z, (if |z| ≤ A then normalCDF l else 1) ∂γ < normalCDF (l+1) := by
  let G := fun a z : ℝ => if |z| ≤ a then normalCDF l else 1
  have hm (a) : AEStronglyMeasurable (G a) γ :=
    (Measurable.ite (measurableSet_le (continuous_abs.measurable : Measurable (fun x : ℝ => |x|)) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  have hlim : Tendsto (fun a => ∫ z, G a z ∂γ) atTop (𝓝 (∫ _z : ℝ, normalCDF l ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall hm) ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun a => Eventually.of_forall fun z => ?_
      unfold G
      split
      · rw [Real.norm_of_nonneg (cdf_range _).1.le]
        exact (cdf_range _).2.le
      · simp
    · apply Eventually.of_forall
      intro z
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop |z|).mono
        (fun a ha => (ite_eq_left ha).symm))
  simp only [integral_const, probReal_univ, one_smul] at hlim
  exact ((eventually_gt_atTop 0).and
    (hlim.eventually_lt_const (normalCDF_strictMono (by linarith : l < l+1)))).exists

end

theorem U_upper {f : ℝ → ℝ} {l b : ℝ} (hf : Continuous f)
    (hb : ∀ z, f z ∈ Icc (normalCDF l) (normalCDF b)) (t x : ℝ) :
    U f t x ≤ b := by
  have h := heat_range hf hb t x
  apply normalCDF_strictMono.le_iff_le.mp
  rw [U, normalCDF_quantile h.1 h.2]
  exact (heat_bounds hf hb t x).2

theorem U_outside {f : ℝ → ℝ} {l b R A : ℝ} (hf : Continuous f)
    (hb : ∀ z, f z ∈ Icc (normalCDF l) (normalCDF b))
    (hout : ∀ z, R ≤ |z| → f z = normalCDF l)
    (htail : ∫ z, (if |z| ≤ A then normalCDF l else 1) ∂γ < normalCDF (l+1))
    {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : R + A ≤ |x|) :
    U f t x ≤ l+1 := by
  have h := heat_range hf hb t x
  apply normalCDF_strictMono.le_iff_le.mp
  rw [U, normalCDF_quantile h.1 h.2]
  apply le_trans _ htail.le
  have hi := flow_integrable (f := fun z => f (x + t*z)) (by fun_prop) (fun z => inside hb _) γ
  let G := fun z : ℝ => if |z| ≤ A then normalCDF l else 1
  have hg : Integrable G γ := by
    apply Integrable.of_bound _ 1
    · refine Eventually.of_forall fun z => ?_
      unfold G
      split
      · rw [Real.norm_of_nonneg (cdf_range _).1.le]
        exact (cdf_range _).2.le
      · simp
    · exact (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
  apply integral_mono hi hg
  intro z
  unfold G
  split
  · rename_i hz
    have hzt : |t*z| ≤ A := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hz
    have hle : |x| ≤ |x+t*z| + |t*z| := by simpa using abs_sub (x+t*z) (t*z)
    exact (hout _ (by linarith)).le
  · exact (inside hb _).2.le

variable {ι : Type} [Fintype ι] [Nonempty ι] {w : ι → ℝ} {l b : ℝ}

/-- A common lower value chosen to outweigh all other coordinates at their upper value. -/
def TailCondition (w : ι → ℝ) (l b : ℝ) : Prop :=
  ∀ i, w i * (l+1-b) + (∑ j, w j) * b ≤ 0

omit [Nonempty ι] in
theorem weighted_upper (hw : ∀ i, 0 < w i) (htail : TailCondition w l b)
    {y : ι → ℝ} (hub : ∀ i, y i ≤ b) {i : ι} (hi : y i ≤ l+1) :
    ∑ j, w j * y j ≤ 0 := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hle := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ =>
    mul_le_mul_of_nonneg_left (hub j) (hw j).le)
  rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (f := w) (Finset.mem_univ _)] at hle
  linarith [htail i, mul_le_mul_of_nonneg_left hi (hw i).le]

theorem gaussian_line (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2*w i ≤ ∑ j, w j)
    (htail : TailCondition w l b) {f : ι → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ i, Continuous (f i)) (hb : ∀ i z, f i z ∈ Icc (normalCDF l) (normalCDF b))
    (hout : ∀ i z, R ≤ |z| → f i z = normalCDF l)
    (h0 : ∀ x : ι → ℝ, (∑ i, w i * x i) = 0 →
      ∑ i, w i * normalQuantile (f i (x i)) ≤ 0) :
    ∑ i, w i * normalQuantile (∫ z, f i z ∂γ) ≤ 0 := by
  have hh : ∑ i, w i * U (f i) 1 0 ≤ 0 := by
    apply maximum_principle (u := fun i => U (f i)) hw hbal
      (fun i => U_continuous (hf i) (hb i))
      (fun i _ ht => U_dx (hf i) (hb i) (hout i) ht)
      (fun i _ ht => U_dxx (hf i) (hb i) (hout i) ht)
      (fun i _ ht => U_dt (hf i) (hb i) (hout i) ht)
    · intro x hx
      simpa [U, H] using h0 x hx
    · obtain ⟨A, ha, had⟩ := normal_tail l
      refine ⟨R+A, by linarith, ?_⟩
      rintro t ht x ⟨i, hi⟩
      exact weighted_upper hw htail (fun j => U_upper (hf j) (hb j) _ _)
        (U_outside (hf i) (hb i) (hout i) had ht hi)
  simpa [U, H] using hh

end LargeKT.Heat
