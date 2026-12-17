module

public import FixT.RateCompare

/-! A centered bilinear bound with a free Young parameter, and moments
of the one-section majorant. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {s i : ℕ} {V : Edge} {T : Table} {θ ξ Δ : ℝ}

private theorem young_root {q E a b w : ℝ} (hq : 0 ≤ q) (he : 0 ≤ E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ Δ) (hw : q*w ≤ 4*b*Δ) (hw' : 0 ≤ w) :
    q*Real.sqrt (E*(w*a)) ≤ b*q*a+Δ*E := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt
    (show 0 ≤ E*(w*a) by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ q*E*a by positivity),sq_nonneg (b*q*a-Δ*E)]

theorem rate_pair (hs : 3 ≤ s) (hx : ξ ≤ 1) (hd : 0 ≤ Δ)
    (hΔ : p s^2*(1+p s) ≤ 16*(1-ξ)*Δ) {f : Edge → ℝ} (hf : ∀ X ⊆ V, 0 ≤ f X)
    (P : Edge → Prop) :
    let z := p (s+1)
    let g := p s
    let q₀ := q (s+1)
    q₀*pair z V f (disjointAvg g V (fun A => flag (P A))) ≤
      ((1+Cube.midpoint g)*bern z V f + 1-ξ)*q₀*prob (s+1) V P + Δ*pair z V f f := by
  let z := p (s+1)
  let g := p s
  let h := fun A => flag (P A)
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  have hq := (probs (show 3 ≤ s+1 by omega)).2.1
  have hp := (prob_bounds (show 3 ≤ s+1 by omega) V P).1
  have h₀ := (energy_bounds hz hz' V f).1.trans (energy_bounds hz hz' V f).2
  have h₁ := (abs_le.mp (centered_cmp hz hz' he hg.le hg' V f h)).2
  have h₂ : variance z V h ≤ bern z V h := by
    have hi : pair z V h h = bern z V h :=
      bern_congr fun A _ => by by_cases hi : P A <;> simp [h,flag,hi]
    rw [variance,hi]; exact sub_le_self _ (sq_nonneg _)
  have h₃ : q (s+1)*width g^2 ≤ 4*(1-ξ)*Δ := by
    unfold width g
    linarith only [hΔ,congrArg (fun a => a*(p s)^2*(1+p s)) (bias_inverse hs)]
  have h₄ := young_root hq.le h₀ hp (sub_nonneg.mpr hx) hd h₃ (sq_nonneg _)
  have h₅ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg (width g))) h₀)
  have h₆ := pair_nonneg hz.le hz'.le hf (show ∀ A ⊆ V, 0 ≤ h A from fun _ _ => flag_nonneg _)
  have h₇ : 0 ≤ Cube.midpoint g := div_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hg')) (by norm_num)
  dsimp only [z,g,h,prob] at *
  linarith only [h₄,mul_le_mul_of_nonneg_left (h₁.trans h₅) hq.le,
    mul_nonneg hq.le (mul_nonneg h₇ h₆)]

def rateFactor (s : ℕ) (θ : ℝ) := 1 + (1-θ)*(1-p s)*odds s

namespace Table

theorem section_mean (hi : i ∈ V) (z : ℝ) (f : Edge → ℝ) :
    bern z (V.erase i) (fun X => f (insert i X)) = bern z V f + Cube.slope z V f i := by
  unfold Cube.slope diff
  rw [bern_sub]
  conv_rhs => lhs; rw [← insert_erase hi,bern_insert (notMem_erase i V),bern_add,bern_mul,bern_mul]
  ring

def deficit (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  1-T.meanJ s V-Cube.slope (p (s+1)) V (T.J s) i

theorem deficit_mean (hi : i ∈ V) (s : ℕ) (T : Table) :
    bern (p (s+1)) (V.erase i) (T.oneDeficit s i) = T.deficit s V i := by
  unfold oneDeficit deficit meanJ
  rw [bern_sub,bern_one,section_mean hi]; ring

theorem deficit_split (ht : Standard (s+1) V T) (hi : i ∈ V)
    {A : Edge} (ha : A ⊆ V.erase i) :
    T.oneDeficit s i A = (1+odds s)*T.d (insert i A) + T.oneMid i A := by
  have hh := ht.nested _ (insert_subset hi (ha.trans (erase_subset ..)))
  by_cases hk : T.K (insert i A)
  · simp [oneDeficit,J,oneMid,mid,middleRow,d,Table.zero,flag,hk,hh hk]
  by_cases hb : T.B (insert i A) <;>
    simp [oneDeficit,J,oneMid,mid,middleRow,d,Table.zero,flag,hk,hb]

theorem majorant_point (hs : 3 ≤ s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hθ : θ ≤ 1) {A : Edge} (ha : A ⊆ V.erase i) :
    let L := T.majorant s i θ A
    let B := rateFactor s θ
    let D := T.oneDeficit s i A
    let M := T.oneMid i A
    M ≤ D ∧ 0 ≤ L ∧ L ≤ B*D ∧ L*L = (1+odds s)*(D-M)+B^2*M := by
  let D := T.d (insert i A)
  let M := T.oneMid i A
  have hD : 0 ≤ D := flag_nonneg _
  have hM : 0 ≤ M := flag_nonneg _
  have hC := odds_pos hs
  have hp := (conditional_bias hs).2.2.2.2
  have hB : 0 ≤ (1-θ)*(1-p s)*odds s :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hp)) hC.le
  have h₁ : D*D = D := by by_cases h : T.zero (insert i A) <;> simp [D,d,flag,h]
  have h₂ : M*M = M := by by_cases h : T.middleRow (insert i A) <;> simp [M,oneMid,mid,flag,h]
  have h₃ : D*M = 0 := by
    by_cases h : T.middleRow (insert i A)
    · exact mul_eq_zero_of_left (flag_not _ (not_not.mpr h.1)) _
    exact mul_eq_zero_of_right _ (flag_not _ h)
  dsimp only [majorant]
  rw [deficit_split ht hi ha]
  change M ≤ (1+odds s)*D + M ∧ _
  refine ⟨le_add_of_nonneg_left (by positivity),add_nonneg
    (add_nonneg (mul_nonneg (by positivity) hD) hM) (mul_nonneg hB hM),?_,?_⟩
  · unfold rateFactor
    dsimp only [D,M] at *
    linarith only [mul_nonneg hB (mul_nonneg (add_nonneg zero_le_one hC.le) hD)]
  · change ((1+odds s)*D+M+_ * M)*((1+odds s)*D+M+_ * M) = (1+odds s)*(((1+odds s)*D+M)-M)+_ * M
    unfold rateFactor
    linarith only [congrArg (fun u => (1+odds s)^2*u) h₁,
      congrArg (fun u => (1+(1-θ)*(1-p s)*odds s)^2*u) h₂,
      congrArg (fun u => 2*(1+odds s)*(1+(1-θ)*(1-p s)*odds s)*u) h₃]

end Table
end
end FixT
