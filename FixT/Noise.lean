module

public import FixT.Fourier

/-! The disjoint conditional law and positive noise kernels in one basis. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT.Cube
noncomputable section
variable {z g θ : ℝ} {V A S : Edge}

def disjointAvg (g : ℝ) (V : Edge) (f : Edge → ℝ) (A : Edge) :=
  bern g (V \ A) f

def noise (z θ : ℝ) (V : Edge) (f : Edge → ℝ) (A : Edge) :=
  ∑ S ∈ V.powerset, θ ^ #S * coeff z V f S * chi z S A

theorem mean_chi (z g : ℝ) (U S : Edge) :
    bern g U (chi z S) = ∏ i ∈ S, ((if i ∈ U then g else 0) - z) / sd z := by
  induction U using Finset.induction_on generalizing S with
  | empty => simp [bern,LargeKT.Bridge.weight,chi,bit]
  | @insert i U hi ih =>
    rw [bern_insert hi]
    by_cases hs : i ∈ S
    · let R := S.erase i
      have hr : i ∉ R := notMem_erase i S
      have hS : S = insert i R := (insert_erase hs).symm
      rw [hS, prod_insert hr, ite_eq_left (mem_insert_self ..)]
      have he : ∏ j ∈ R, ((if j ∈ insert i U then g else 0)-z)/sd z =
          ∏ j ∈ R, ((if j ∈ U then g else 0)-z)/sd z := by
        exact prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hr]
      rw [he, ← ih R, ← bern_mul]
      apply bern_congr
      intro A ha
      simp only [chi_insert hr, chi_ignore hr, bit, ite_eq_right (notMem_mono ha hi),
        mem_insert_self, ite_true]
      ring
    · have he : ∏ j ∈ S, ((if j ∈ insert i U then g else 0)-z)/sd z =
          ∏ j ∈ S, ((if j ∈ U then g else 0)-z)/sd z := by
        exact prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hs]
      rw [he, ← ih S]
      exact bern_congr fun A _ => by rw [chi_ignore hs]; ring

theorem disjoint_eigen (hg : g * (1-z) = z) (hs : S ⊆ V) (A : Edge) :
    disjointAvg g V (chi z S) A = (-g)^#S * chi z S A := by
  rw [disjointAvg, mean_chi, chi, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  unfold bit
  by_cases h : i ∈ A
  · simp only [mem_sdiff, h, not_true_eq_false, and_false, ite_false, ite_true]
    rw [← mul_div_assoc, neg_mul, hg]; ring
  · simp only [mem_sdiff, hs hi, h, not_false_eq_true, and_self, ite_true, ite_false]
    rw [← mul_div_assoc]
    congr 1
    linarith

theorem disjoint_noise (hz : 0 < z) (hz' : z < 1) (hg : g*(1-z) = z)
    (V : Edge) (f : Edge → ℝ) (A : Edge) :
    disjointAvg g V f A = noise z (-g) V f A := by
  let U := V \ A
  have he : bern g U f = bern g U
      (fun X => ∑ S ∈ V.powerset, coeff z V f S * chi z S X) :=
    bern_congr fun X hx => (reconstruction hz hz' _ _ (hx.trans (sdiff_subset ..))).symm
  rw [disjointAvg, he, bern_sum g U V.powerset (fun S X => coeff z V f S * chi z S X)]
  refine sum_congr rfl fun S hs => ?_
  have hh := disjoint_eigen hg (mem_powerset.mp hs) A
  unfold disjointAvg at hh
  rw [bern_mul,hh]
  ring

theorem noise_pair (z θ : ℝ) (V : Edge) (f h : Edge → ℝ) :
    pair z V f (noise z θ V h) =
      ∑ S ∈ V.powerset, θ^#S * coeff z V f S * coeff z V h S := by
  unfold pair noise
  simp_rw [mul_sum]
  rw [bern_sum z V V.powerset (fun S A => f A * (θ^#S * coeff z V h S * chi z S A))]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_right_comm _ (coeff z V f S)]
  unfold coeff
  rw [← bern_mul _ _ (θ^#S * bern z V (fun A => h A * chi z S A))]
  exact bern_congr fun A _ => by ring

theorem noise_kernel (z θ : ℝ) (V : Edge) (f : Edge → ℝ) (A : Edge) :
    noise z θ V f A = bern z V (fun Y =>
      f Y * ∏ i ∈ V, (1 + θ * bit z i Y * bit z i A)) := by
  simp_rw [prod_one_add, mul_sum]
  rw [bern_sum z V V.powerset
    (fun S Y => f Y * ∏ i ∈ S, θ * bit z i Y * bit z i A)]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_right_comm,coeff, ← bern_mul]
  apply bern_congr
  intro Y _
  simp only [chi,prod_mul_distrib,prod_const]
  ring

theorem noise_nonneg (hz : 0 < z) (hz' : z < 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    {f : Edge → ℝ} (hf : ∀ Y ⊆ V, 0 ≤ f Y) (A : Edge) :
    0 ≤ noise z θ V f A := by
  rw [noise_kernel, ← bern_const z V 0]
  refine bern_le hz.le hz'.le fun Y hy => mul_nonneg (hf Y hy) ?_
  refine prod_nonneg fun i _ => ?_
  have hd := sd_pos hz hz'
  have h1 : 0 < 1-z := sub_pos.mpr hz'
  have hmix : 1 + θ * ((1-z)/sd z) * ((0-z)/sd z) = 1-θ := by
    field_simp
    rw [sd_sq hz hz']
    ring
  unfold bit
  split_ifs
  · positivity
  · rw [hmix]; linarith
  · rw [mul_right_comm,hmix]; linarith
  · rw [mul_assoc, ← sq]; exact add_nonneg zero_le_one (mul_nonneg hθ (sq_nonneg _))

end
end FixT.Cube
