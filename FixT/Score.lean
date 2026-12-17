module

public import FixT.Residual
public import FixT.AnalyticBounds

/-! Finite score and common-square estimates before any subsequence is taken. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {T : Table} {V : Edge} {s : ℕ}

theorem conditional_bias (hs : 3 ≤ s) :
    0 < p (s+1) ∧ p (s+1) < 1 ∧ p s*(1-p (s+1)) = p (s+1) ∧ 0 < p s ∧ p s ≤ 1 := by
  obtain ⟨hp,hq,hpq⟩ := probs (show 3 ≤ s+1 by omega)
  obtain ⟨hg,hu,hgu⟩ := probs hs
  refine ⟨hp,by linarith,?_,hg,by linarith⟩
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  rw [p,p,Nat.cast_succ]; field_simp; ring

namespace Table

def linearEnergy (T : Table) (s : ℕ) (V : Edge) := energy (p (s+1)) V (T.J s)
def secondMoment (T : Table) (s : ℕ) (V : Edge) := pair (p (s+1)) V (T.J s) (T.J s)
def meanJ (T : Table) (s : ℕ) (V : Edge) := bern (p (s+1)) V (T.J s)
def F (T : Table) (s : ℕ) (A : Edge) := x s + (1-x s) * T.J s A

theorem meanJ_formula (s : ℕ) (V : Edge) (T : Table) :
    T.meanJ s V = prob (s+1) V T.K - odds s * prob (s+1) V T.zero := by
  rw [meanJ]
  unfold J
  rw [bern_sub,bern_mul]; rfl

theorem second_formula (hn : Below V T.K T.B) (s : ℕ) :
    T.secondMoment s V = prob (s+1) V T.K + (odds s)^2 * prob (s+1) V T.zero := by
  unfold secondMoment pair prob
  rw [← bern_mul,← bern_add]
  apply bern_congr
  intro A ha
  by_cases hk : T.K A
  · simp [J,flag,Table.zero,hk,hn A ha hk]
  by_cases hb : T.B A <;> simp [J,flag,Table.zero,hk,hb,sq]

theorem normalize_J (T : Table) (hs : 3 ≤ s) (V : Edge) :
    let ℓ := prob (s+1) V T.K + prob (s+1) V T.zero
    T.meanJ s V = p s * rho s * ℓ + (1+odds s) * (T.value (s+1) V - x (s+1)) := by
  have hp : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  dsimp only
  rw [meanJ_formula,rho,mul_div_cancel₀ _ (show p s ≠ 0 from (by unfold p; positivity))]
  rw [zero_mass,value,show x (s+1) = 1-baseMass s by simp [x,baseMass]]
  ring

theorem normalize_second (hn : Below V T.K T.B) (s : ℕ) :
    let ℓ := prob (s+1) V T.K + prob (s+1) V T.zero
    T.secondMoment s V = (x (s+1)+baseMass s*odds s^2)*ℓ +
      (1-odds s^2)*(T.value (s+1) V - x (s+1)) := by
  dsimp only
  rw [second_formula hn,zero_mass,value,show x (s+1) = 1-baseMass s by simp [x,baseMass]]
  ring

theorem energy_bound (hs : 3 ≤ s) (T : Table) (V : Edge) :
    0 ≤ T.linearEnergy s V ∧ T.linearEnergy s V ≤ T.secondMoment s V :=
  energy_bounds (conditional_bias hs).1 (conditional_bias hs).2.1 _ _

theorem mean_Z (hs : 3 ≤ s) (T : Table) (V : Edge) :
    bern (p (s+1)) V (T.Z s V) = -T.meanJ s V / p s := by
  obtain ⟨hp,hp',he,_⟩ := conditional_bias hs
  exact response_mean hp hp' he V (T.J s)

theorem score_upper (hs : 3 ≤ s) (T : Table) (V : Edge) :
    pair (p (s+1)) V (T.F s) (T.Z s V) ≤
      -x s * T.meanJ s V / p s +
      (1-x s)*((1-p s^2)*T.linearEnergy s V + p s^2*T.secondMoment s V) := by
  obtain ⟨hp,hp',he,hg,hg'⟩ := conditional_bias hs
  have h := mixed_estimate hp hp' he hg hg' V (T.J s)
  have hx : 0 ≤ 1-x s := by linarith [(phase_bounds hs).2,(probs hs).2.2,(probs hs).1]
  have heq : pair (p (s+1)) V (T.F s) (T.Z s V) =
      x s * bern (p (s+1)) V (T.Z s V) + (1-x s) * pair (p (s+1)) V (T.J s) (T.Z s V) := by
    unfold F pair
    simp only [add_mul,mul_assoc,bern_add,bern_mul]
  rw [heq,T.mean_Z hs]
  exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h hx)

theorem score_lower (hs : 3 ≤ s) (hu : Upper s) (h : T.Legal V (s+1))
    (hn : Below V T.K T.B) :
    0 ≤ pair (p (s+1)) V (fun A => flag (T.K A)) (T.Z s V) ∧
      pair (p (s+1)) V (fun A => flag (T.K A)) (T.Z s V) ≤
      pair (p (s+1)) V (T.F s) (T.Z s V) := by
  obtain ⟨hp,hp',_⟩ := conditional_bias hs
  have hx := (phase_bounds hs).1
  have hr : 0 < 1-x s := by linarith [(phase_bounds hs).2,(probs hs).2.2,(probs hs).1]
  constructor
  · rw [← bern_const (p (s+1)) V 0]
    apply bern_le hp.le hp'.le
    intro A ha
    by_cases hk : T.K A
    · exact mul_nonneg (flag_nonneg _) (z_nonneg hs hu h hn ha (hn A ha hk))
    · simp [flag,hk]
  apply bern_le hp.le hp'.le
  intro A ha
  by_cases hb : T.B A
  · apply mul_le_mul_of_nonneg_right _ (z_nonneg hs hu h hn ha hb)
    by_cases hk : T.K A <;> simp [F,J,Table.zero,hb,hk,flag]; linarith
  have hne := mt (hn A ha) hb
  simp only [F,J,Table.zero,flag_not _ hne,flag_of _ hb,odds,mul_one,zero_sub,
    mul_neg,mul_div_cancel₀ _ hr.ne',add_neg_cancel,zero_mul,le_refl]

theorem common_square (hs : 3 ≤ s) (T : Table) (V : Edge) :
    let g := p s
    let Z := T.Z s V
    pair (p (s+1)) V Z Z + g*(1-g)*pair (p (s+1)) V (fun A => odds s + T.J s A) Z ≤
      (1+g*(1-g)-g^3)*T.linearEnergy s V + g^3*T.secondMoment s V +
        (g⁻¹^2-(1-g)-g^3)*T.meanJ s V^2 - (1-g)*odds s*T.meanJ s V := by
  obtain ⟨hp,hp',he,hg,hg'⟩ := conditional_bias hs
  have h := square_estimate hp hp' he hg hg' V (T.J s)
  have heq : pair (p (s+1)) V (fun A => odds s + T.J s A) (T.Z s V) =
      odds s * bern (p (s+1)) V (T.Z s V) + pair (p (s+1)) V (T.J s) (T.Z s V) := by
    simp only [pair,add_mul,bern_add,bern_mul]
  dsimp only
  rw [heq,T.mean_Z hs,mul_add]
  have hh : p s*(1-p s)*(odds s*(-T.meanJ s V/p s)) = -((1-p s)*odds s*T.meanJ s V) := by
    field_simp
  rw [hh,add_comm (-_),← add_assoc,sub_eq_add_neg]
  exact add_le_add h le_rfl

end Table
end
end FixT
