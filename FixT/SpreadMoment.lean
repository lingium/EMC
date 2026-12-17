module

public import FixT.SpreadEnergy

/-! Second and fourth moment estimates for the signal outside the head. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Spread
noncomputable section
variable {s : ℕ} {V H : Edge} {T : Table} {k : ℝ}

theorem signal_second (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (hi : ∀ j ∈ H, T.Up V j)
    (hk : 0 ≤ k) :
    pair (p (s+1)) (V \ H) (signal s T H k) (signal s T H k) ≤
      alpha s T V H + k^2*odds (s+1)*beta s T V H := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have hA := odds_pos (by omega : 3 ≤ s+1)
  rw [alpha,beta,← bern_mul,← bern_add]
  refine bern_le hz.le hz'.le fun A ha => ?_
  obtain ⟨hf,hf'⟩ := T.F_bounds (by omega : 3 ≤ s+1) A
  obtain ⟨ht,ht'⟩ := tail_bounds hs hH hh hi ha
  unfold signal
  have hu := ht'.trans (mul_le_of_le_one_right hA.le (sub_le_self _ hf))
  linarith only [mul_le_mul_of_nonneg_left hf' hf,
    mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg k) ht),mul_nonneg hk (mul_nonneg hf ht)]

theorem tau_bounds (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (hi : ∀ j ∈ H, T.Up V j) :
    0 ≤ tau s T V H ∧ tau s T V H ≤ alpha s T V H + odds (s+1)*beta s T V H := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have ht := energy_bounds hz hz' (V \ H) (signal s T H 1)
  exact ⟨ht.1,ht.2.trans (by simpa only [one_pow,one_mul] using signal_second hs hH hh hi zero_le_one)⟩

def control (s : ℕ) (a b : ℝ) :=
  a*((factor s*b-a)/p s) + p s^2*a + p s*(1+p s)*(factor s)^2*odds (s+1)*b/4

theorem signal_score (hs : 10 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hH : H ⊆ V) (hh : #H = s) (hi : ∀ j ∈ H, T.Up V j) :
    let a := alpha s T V H
    let b := beta s T V H
    level s * a ≤ control s a b + tau s T V H ∧
      level s * a ≤ control s a b + M s T V H + (factor s-1)/4*tau s T V H := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs'
  let p₀ := p (s+1)
  let g := p s
  let Z := response s T V H
  let f := T.F (s+1)
  let j := tail T s H
  let c := factor s
  let U := V \ H
  let a := alpha s T V H
  let b := beta s T V H
  have hc : 0 ≤ c := zero_le_one.trans (factor_bounds hs).1
  have h₀ : level s*a ≤ pair p₀ U f Z := by
    unfold a alpha
    rw [← bern_mul]
    apply bern_le hz.le hz'.le
    intro A ha
    rcases (T.F_bounds (by omega : 3 ≤ s+1) A).1.eq_or_lt with h0|h0
    · unfold f; rw [← h0,zero_mul,mul_zero]
    · exact (mul_comm ..).le.trans
        (mul_le_mul_of_nonneg_left (high_on_positive hs' hu h hH hh hi ha h0) h0.le)
  have h₁ := mixed_orth (f := f) (h := fun A => c*j A) hz hz' hg hg' he U
  have h₂ : pair p₀ U (fun A => f A-c*j A/2) (fun A => f A-c*j A/2) ≤
      a + (c/2)^2*odds (s+1)*b := by
    have heq : (fun A => f A-c*j A/2) = signal s T H (c/2) := by
      funext A; unfold signal f j;ring
    rw [heq]
    exact signal_second hs' hH hh hi (by positivity)
  have h₃ : pair p₀ U (fun A => c*j A) (fun A => c*j A) ≤ c^2*odds (s+1)*b := by
    unfold b beta
    rw [← bern_mul]
    apply bern_le hz.le hz'.le
    intro A ha
    obtain ⟨hl,hr⟩ := tail_bounds hs' hH hh hi ha
    have hu' := hr.trans (mul_le_of_le_one_right (odds_pos (by omega : 3 ≤ s+1)).le
      (sub_le_self _ (T.F_bounds (by omega) A).1))
    unfold j
    linarith only [mul_le_mul_of_nonneg_right hu' (mul_nonneg (sq_nonneg c) hl)]
  have hm : -bern p₀ U (fun A => f A-c*j A)/g = (c*b-a)/g := by
    rw [bern_sub,bern_mul,neg_sub];rfl
  have hbound : level s*a ≤ control s a b +
      pair p₀ U (first p₀ U (signal s T H c)) f := by
    change pair p₀ U f Z ≤ a*(-bern p₀ U (fun A => f A-c*j A)/g) +
      pair p₀ U (first p₀ U (signal s T H c)) f +
      g^2*pair p₀ U (fun A => f A-c*j A/2) (fun A => f A-c*j A/2) +
      g/4*pair p₀ U (fun A => c*j A) (fun A => c*j A) at h₁
    rw [hm] at h₁
    unfold control
    unfold c g at *
    linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (p s)),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ p s/4 by positivity)]
  obtain ⟨_,_,h₄,h₅⟩ := slope_comparison hs h hH
  exact ⟨hbound.trans (add_le_add le_rfl h₄),hbound.trans
    ((add_le_add le_rfl h₅).trans_eq (add_assoc ..).symm)⟩

theorem tangent_fourth (x u : ℝ) : 4*u^3*x-3*u^4 ≤ x^4 := by
  linarith only [mul_nonneg (sq_nonneg (x-u)) (sq_nonneg (x+u)),
    mul_nonneg (sq_nonneg (x-u)) (sq_nonneg u)]

theorem fourth_lower (hs : 10 ≤ s) (hH : H ⊆ V) (hh : #H = s) (hi : ∀ j ∈ H, T.Up V j)
    (u : ℝ) :
    let a := alpha s T V H
    let b := beta s T V H
    let m := M s T V H
    let v := tau s T V H
    4*u^3*m - 3*u^4*a + 9/16*(4*(-2*u/3)^3*(m-v)-3*(-2*u/3)^4*b) ≤
      bern (p (s+1)) (V \ H) (fun A => Y s T V H A ^ 4) := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨hz,hz',_⟩ := conditional_bias hs'
  have he := tail_mixed hs' T V H
  dsimp only
  rw [← he,M,alpha,beta,pair,pair,← bern_mul,← bern_mul,← bern_mul,← bern_mul,← bern_sub,
    ← bern_sub,← bern_mul,← bern_add]
  apply bern_le hz.le hz'.le
  intro A ha
  obtain ⟨h₁,h₂⟩ := tail_bounds hs' hH hh hi ha
  have hp := (T.F_bounds (by omega : 3 ≤ s+1) A).1
  have hweight : T.F (s+1) A + 9/16*tail T s H A ≤ 1 := by
    have he := (T.F_bounds (by omega : 3 ≤ s+1) A).2
    have hq := h₂.trans (mul_le_mul_of_nonneg_right (odds_cap hs).2 (sub_nonneg.mpr he))
    linarith only [he,hq]
  linarith only [mul_le_mul_of_nonneg_right (tangent_fourth (Y s T V H A) u) hp,
    mul_le_mul_of_nonneg_right (tangent_fourth (Y s T V H A) (-2*u/3)) h₁,
    mul_le_mul_of_nonneg_right hweight (pow_nonneg (sq_nonneg (Y s T V H A)) 2)]

theorem fourth_upper (hs : 10 ≤ s) (hH : H ⊆ V) (hh : #H = s)
    (hw : ∀ i ∈ V \ H, |W s T V i| ≤ k) :
    bern (p (s+1)) (V \ H) (fun A => Y s T V H A ^ 4) ≤
      tau s T V H*(3*tau s T V H+(1-39/10*p s)*k^2) := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs'
  let w := Cube.slope (p (s+1)) (V \ H) (signal s T H 1)
  have hi := (small_bias hs).2
  have ht : 0 ≤ 1-4*p s+p s^2 := by nlinarith
  have hv : (1-4*p s+p s^2) ≤ (1-39/10*p s) := by nlinarith
  have hh' : ∑ i ∈ V \ H, w i^4 ≤ k^2 * ∑ i ∈ V \ H, w i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have he : w i = W s T V i := slope_signal hs' hH hh T hi
    have hq : w i^2 ≤ k^2 := sq_le_sq.mpr
      ((show |w i| ≤ k from he.symm ▸ hw i hi).trans (le_abs_self _))
    rw [show w i^4=w i^2*w i^2 by ring]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
  rw [Y,first_eq_lin hz hz' he,lin_fourth he,tau,energy_sum hz hz' he]
  unfold w at hh'
  linarith only [mul_le_mul_of_nonneg_left hh' (mul_nonneg hg.le ht),
    mul_le_mul_of_nonneg_right hv (mul_nonneg (mul_nonneg hg.le (sq_nonneg k))
      (sum_nonneg (s := V \ H) (f := fun i => Cube.slope (p (s+1)) (V \ H) (signal s T H 1) i ^ 2) (fun _ _ => sq_nonneg _)))]

end
end FixT.Spread
