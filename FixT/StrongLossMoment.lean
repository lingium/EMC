module

public import FixT.StrongLossSection

/-! The two section contributions cancel the term involving the downward
jump probability β. The sole remaining estimate uses an absolute moment. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube
namespace FixT.Heavy
noncomputable section

variable {s i : ℕ} {V A : Edge} {T : Table}

theorem positive_mean {z v : ℝ} {R : Edge → ℝ} (hz : 0 < z) (hz' : z < 1)
    (hr : bern z V R = 0) (hv : pair z V R R ≤ v) (d : ℝ) :
    bern z V (fun A => max 0 (d-R A)) ≤ (d+Real.sqrt (d^2+v))/2 := by
  let F := fun A => d-R A
  have hh : pair z V F F ≤ d^2+v := by
    have he : (fun A => F A*F A) = fun A => d^2-2*d*R A+R A*R A := by
      funext A;unfold F;ring
    rw [pair,he,bern_add,bern_sub,bern_const,bern_mul,hr,mul_zero,sub_zero]
    exact add_le_add le_rfl hv
  have ha := (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt ((bern_abs_sq hz hz' V F).trans hh)))
  have hx : (fun A => 2*max 0 (d-R A)) = fun A => F A+|F A| := by
    funext A
    change 2*max 0 (F A) = _
    rcases le_total 0 (F A) with h|h
    · rw [max_eq_right h,abs_of_nonneg h];ring
    rw [max_eq_left h,abs_of_nonpos h];ring
  have hm : bern z V F = d := by unfold F;rw [bern_sub,bern_const,hr,sub_zero]
  rw [le_div_iff₀ (by norm_num),mul_comm,← bern_mul,hx,bern_add,hm]
  exact add_le_add le_rfl ha

def positiveBound (s : ℕ) (μ η : ℝ) :=
  (center s μ + Real.sqrt ((center s μ)^2+square s μ η))/2

theorem defect_mean (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Down V i) :
    let z := p (s+1)
    let μ := sectionMean s (prob (s+1) V T.middleRow) (T.beta (s+1) V i) (T.eta (s+1) V i)
    bern z V (defect s T V) ≤ q (s+1)*positiveBound s μ (T.eta (s+1) V i) +
      z/4*prob (s+1) V T.K := by
  intro z μ
  let W := V.erase i
  let F := reduced s T i
  let R := remainder z (p s) W F
  let M := fun A => max 0 (center s μ-R A)
  have hh : bern z W F = μ := reduced_mean hs ht hi hd
  obtain ⟨hz,hz',he,_,_⟩ := conditional_bias hs
  have hv := reduced_square hs ht hi
  change pair z W R R ≤ square s (bern z W F) (T.eta (s+1) V i) at hv
  rw [hh] at hv
  have hM : bern z W M ≤ positiveBound s μ (T.eta (s+1) V i) :=
    positive_mean hz hz' (remainder_mean hz hz' he W F) hv (center s μ)
  have h₀ : bern z W (defect s T V) ≤ bern z W M + z/4*((1+p s)*T.beta (s+1) V i) := by
    rw [← Table.falls_mean hs,← bern_mul,← bern_add]
    apply bern_le hz.le hz'.le
    intro A ha
    unfold M
    rw [← hh]
    exact section_zero hs hu ht hi hd ha
  have h₁ : bern z W (fun A => defect s T V (insert i A)) ≤
      1/4*(prob (s+1) V T.K - T.beta (s+1) V i) := by
    rw [← hd.keep_mean hs hi,← bern_mul]
    exact bern_le hz.le hz'.le fun _ ha => section_one hs hu ht hi ha
  have hq := (probs (by omega : 3 ≤ s+1)).2.1
  have h2 : 1-z = q (s+1) := by unfold z;linarith [(probs (by omega : 3 ≤ s+1)).2.2]
  conv_lhs => rw [← insert_erase hi,bern_insert (notMem_erase i V),bern_add,bern_mul,bern_mul,h2,insert_erase hi]
  change q (s+1)*bern z W (defect s T V)+z*bern z W (fun A => defect s T V (insert i A)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₀ hq.le,mul_le_mul_of_nonneg_left hM hq.le,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ z from hz.le),
    congrArg (fun t => z*T.beta (s+1) V i*t) (bias_inverse hs)]

namespace Data
open Quartic
variable {W : Data}

theorem penalty_bound (h : W.Good) {z : ℝ} (hz : 0 ≤ z) :
    W.params.penalty z ≤ W.G*max 0 (1/4-z) := by
  obtain ⟨_,_,hr,hs,hj,_⟩ := h.geom
  have hs₁ : lossSlope W.params.β W.params.δ W.params.j W.params.l₁ ^ 2 /
      lossDenom W.params.R₁ W.params.δ W.params.z₀ - (3/4+W.params.Ω) = W.St/W.Rt := by
    rw [W.l₁_eq,W.R₁_eq]
    change (W.L₁-3/2*(W.β+2*W.δ*W.j))^2/W.Rt-(3/4+0) = _
    unfold St
    field_simp
    ring
  have hG : W.G = 2*W.J+(W.St/W.Rt)*(1/4) := by
    unfold G Fk
    field_simp
  let d := max 0 (1/4-z)
  have hd : d ≤ 1/4 := max_le (by norm_num) (sub_le_self _ hz)
  have hl : 0 ≤ d := le_max_left ..
  rw [Params.penalty,W.J_eq,max_eq_right hj.le,hs₁,max_eq_right (div_pos hs hr).le,hG]
  change 2*W.J*d+W.St/W.Rt*d^2 ≤ (2*W.J+W.St/W.Rt*(1/4))*d
  linarith only [mul_nonneg (div_pos hs hr).le (mul_nonneg hl (sub_nonneg.mpr hd))]

end Data

theorem extra_le (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) (ha : A ⊆ V) :
    (input s).params.extra T s V A ≤ (input s).G*defect s T V A := by
  unfold Quartic.Params.extra defect
  by_cases hk : T.K A
  · rw [flag_of _ hk,one_mul,one_mul]
    exact Data.penalty_bound (good hs) (z_nonneg hs hu ht.legal ht.nested ha (ht.nested _ ha hk))
  simp [flag,hk]

theorem finite_loss (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    let z := p (s+1)
    let μ := sectionMean s (prob (s+1) V T.middleRow) (T.beta (s+1) V i) (T.eta (s+1) V i)
    bern z V ((input s).params.extra T s V) ≤ (input s).G *
      (q (s+1)*positiveBound s μ (T.eta (s+1) V i) + z/4*prob (s+1) V T.K) := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  intro z μ
  apply le_trans _ (mul_le_mul_of_nonneg_left (defect_mean hs hu ht hi hd) (good hs).G_pos.le)
  rw [← bern_mul]
  exact bern_le hz.le hz'.le fun _ ha => extra_le hs hu ht ha

end
end FixT.Heavy
