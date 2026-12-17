module

public import FixT.StrongLossMoment

/-! Reduction of the square-root bound to a scalar comparison. -/

@[expose] public section
open Real LargeKT FixT.Cube
namespace FixT.Heavy
noncomputable section

def gap (g C q m μ f : ℝ) :=
  4*f*(f+(1+Cube.midpoint g)*μ-Cube.midpoint g-q/4) -
    width g^2*(μ-μ^2+(C-1)*m)

variable {g C q₀ m μ η a f : ℝ}

theorem many_gap (hg : 0 < g) (hu : g ≤ 1/4) (hc : C ≤ 172/100-135/100*g)
    (hq : (1+g)*q₀ = 1) (hm : 1/4 ≤ m) :
    let Q := 1+g
    let l := 51/500-39/500*g
    let F := g*Q*l
    0 < F ∧ 0 ≤ gap g C q₀ m (Q*m) F := by
  intro Q l F
  have hl : 0 < l := by unfold l;linarith
  have hQ : 0 < Q := by unfold Q;positivity
  have h₀ : Q^2*(Q/4-Q^2/16+(C-1)/4) <
      16*l*(Q^2*l+(1+3*g+3*g^2-g^3)/8) := by
    refine lt_of_le_of_lt ?_ (Bernstein.loss_base g hg.le hu)
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub hc le_rfl) (by norm_num))) (sq_nonneg _)
  have h₁ : g*(Q-Q^2/2+C-1) < 16*l*(1+Cube.midpoint g) := by
    refine lt_of_le_of_lt ?_ (Bernstein.loss_slope g hg.le hu)
    exact mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl hc) le_rfl) hg.le
  refine ⟨mul_pos (mul_pos hg hQ) hl,?_⟩
  have A := mul_le_mul_of_nonneg_left h₀.le (sq_nonneg g)
  have B := mul_le_mul_of_nonneg_left h₁.le
    (mul_nonneg (mul_nonneg hg.le (sq_nonneg Q)) (sub_nonneg.mpr hm))
  have D := mul_nonneg (sq_nonneg (g*Q^2)) (sq_nonneg (m-1/4))
  have E := congrArg (fun t => g*l*t) hq
  unfold gap F Cube.midpoint width Q at *
  linarith only [A,B,D,E]

theorem small_base (ha' : a ≤ 31/50) :
    let μ₀ := max (1/3) (a+13/80)
    let F := (83/2500-19/400*a)*(4/3)
    0 ≤ gap (1/3) (5/4) (3/4) (1/4) μ₀ F := by
  dsimp only [gap,Cube.midpoint,width]
  rcases le_total (a+13/80) (1/3) with h|h
  · rw [max_eq_left h]
    linarith only [h,sq_nonneg (41/240-a)]
  rw [max_eq_right h]
  linarith only [h,ha',mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha')]

theorem small_gap (ha' : a ≤ 31/50) (hm : 1/4 ≤ m)
    (hμ : 4/3*m ≤ μ) (hμ' : a+13/20*m ≤ μ) :
    let F := (83/2500-19/400*a)*(4/3)
    0 < F ∧ 0 ≤ gap (1/3) (5/4) (3/4) m μ F := by
  intro F
  have hf : 0 < F := by unfold F;linarith
  let μ₀ := max (1/3) (a+13/80)
  have h₀ : μ₀+13/20*(m-1/4) ≤ μ := by
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith)
  have h₁ : μ₀ ≤ μ := by linarith
  have h₂ : 0 ≤ 4*(10/9)*F-4/81*(18/13-2*μ₀) := by
    unfold F μ₀
    linarith only [ha',le_max_right ((1:ℝ)/3) (a+13/80)]
  have hB : 0 ≤ gap (1/3) (5/4) (3/4) (1/4) μ₀ F := small_base ha'
  refine ⟨hf,?_⟩
  unfold gap Cube.midpoint width at hB ⊢
  linarith only [hB,h₀,mul_nonneg h₂ (sub_nonneg.mpr h₁),sq_nonneg (μ-μ₀)]


variable {s : ℕ} {b : Chain s}

theorem gap_limit (hs : 3 ≤ s) (hm : 1/4 ≤ b.m) (k : b.Peak)
    (ha' : b.a ≤ (input s).aH) :
    let W := input s
    let F := W.charge b.a*W.Q
    let μ := sectionMean s b.a k.β k.η
    0 < F ∧ 0 ≤ gap (p s) (odds s) (q (s+1)) b.m μ F := by
  obtain ⟨h₁,_,_,h₂⟩ := k.bounds hs
  have h₃ := k.identity hs
  rcases hs.eq_or_lt with h|h
  · subst s
    have h₄ := k.eta_nonneg
    norm_num [sectionMean,input,Data.charge,Data.Q,Data.aH,p,q,odds,x] at h₁ h₂ h₃ ha' ⊢
    constructor
    · linarith
    exact (small_gap ha' hm (μ := 4/3*(k.β+5/4*k.η)+(b.a-k.η-1/3*k.β))
      (by linarith) (by linarith)).2
  have hp : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  have hx : s ≠ 3 := by omega
  simp only [sectionMean,ite_eq_right hx,add_zero,← h₃,input,Data.charge,Data.Q,
    decide_eq_true_eq]
  rw [mul_right_comm (p s)]
  exact many_gap (probs hs).1 hp (LogComparison.simple_ranges h).2.2.1.le (bias_inverse hs) hm

theorem positive_limit (hs : 3 ≤ s) (hm : 1/4 ≤ b.m) (k : b.Peak)
    (ha' : b.a ≤ (input s).aH) :
    0 ≤ square s (sectionMean s b.a k.β k.η) k.η →
    positiveBound s (sectionMean s b.a k.β k.η) k.η ≤ (input s).charge b.a*(input s).Q := by
  let F := (input s).charge b.a*(input s).Q
  let μ := sectionMean s b.a k.β k.η
  let d := center s μ
  obtain ⟨hf,hgap⟩ := gap_limit hs hm k ha'
  intro hv
  change 0 ≤ square s μ k.η at hv
  have h₀ : square s μ k.η ≤ 4*F*(F-d) := by
    unfold square
    unfold gap at hgap
    change 0 ≤ 4*F*(F+(1+Cube.midpoint (p s))*μ-Cube.midpoint (p s)-q (s+1)/4) -
      width (p s)^2*(μ-μ^2+(odds s-1)*b.m) at hgap
    unfold d center
    linarith only [hgap,mul_le_mul_of_nonneg_left (k.bounds hs).2.2.2
      (mul_nonneg (sq_nonneg (width (p s))) (sub_nonneg.mpr (odds_gt_one hs).le))]
  have hF : 0 < F := hf
  have hd : 0 ≤ F-d := nonneg_of_mul_nonneg_right (hv.trans h₀) (by positivity)
  change (d+Real.sqrt (d^2+square s μ k.η))/2 ≤ F
  have hh : Real.sqrt (d^2+square s μ k.η) ≤ 2*F-d :=
    Real.sqrt_le_iff.mpr ⟨by linarith,by linarith only [h₀]⟩
  linarith

end
end FixT.Heavy
