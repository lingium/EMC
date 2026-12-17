module

public import FixT.ShiftEnergy

/-! A lower bound on the mixed moment in terms of a translated square
on the zero level. The shift need not be fixed before choosing the table. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {h g C z : ℝ} {T : Table} {s : ℕ} {V : Edge}

def shiftPenalty (g C h : ℝ) :=
  g^2*(C-(1+g)/2)^2/(4*(1+g)*(1-g/(4*h)))

theorem middle_square (hg : 0 < g) (hg' : g ≤ 1) (hh : 1 ≤ h) (C y : ℝ) :
    g*C*y - g*(1+g)*h/4 - shiftPenalty g C h ≤
      (y-2*h)*((1+g)*y) - g*(1+g)/(4*h)*(y-h)^2 + 2*h*(1+g)*y := by
  have hp : 0 < h := by linarith
  have hu : 0 < 1-g/(4*h) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  let R := (1+g)*(1-g/(4*h))
  have hr : 0 < R := by unfold R; positivity
  have he : shiftPenalty g C h = (g*(C-(1+g)/2))^2/(4*R) := by
    rw [shiftPenalty,mul_pow]; unfold R; ring
  have hl : g*(C-(1+g)/2)*y - shiftPenalty g C h ≤ R*y^2 := by
    rw [he,sub_le_comm,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (2*R*y - g*(C-(1+g)/2))]
  unfold R at hl
  have ht : g/(4*h)*h = g/4 := by field_simp
  have ht' : g*(1+g)/(4*h) = (1+g)*(g/(4*h)) := by ring
  rw [ht']
  linarith only [hl,congrArg (fun x => (1+g)*(2*y-h)*x) ht]

def Table.shiftTerm (T : Table) (s : ℕ) (h : ℝ) (A : Edge) (y : ℝ) :=
  (1 - T.J s A)*y - 2*h*flag (T.middleRow A)

def Table.zeroTerm (T : Table) (s : ℕ) (h : ℝ) (A : Edge) (y : ℝ) :=
  (1 + odds s)*flag (T.zero A)*(y+h)^2

theorem shift_point (hs : 3 ≤ s) (hh : 1 ≤ h) (hn : Below V T.K T.B) {A : Edge}
    (ha : A ⊆ V) (y z μ : ℝ) (hz : T.B A → 0 ≤ z) :
    let g := p s
    let C := odds s
    let J := T.J s A
    let G := T.shiftTerm s h A y
    let L := g*(1+g)/(4*h)
    ((1+g)-L*(1+C)) * T.zeroTerm s h A y - (1+g)*h^2*(1+C)*flag (T.zero A) +
      (μ + g*C - 2*h*(1+g))*((1-J)*y) -
      (2*h*μ + g*(1+g)*h/4 + shiftPenalty g C h)*flag (T.middleRow A) + y*(J*z) ≤
    y*z + (G*((1+g)*y - g*J + μ) - L*(G-h*J+h)^2 - G*z) := by
  obtain ⟨_,_,_,hg,hg'⟩ := conditional_bias hs
  dsimp only [Table.zeroTerm,Table.shiftTerm]
  by_cases hb : T.B A
  · by_cases hk : T.K A
    · simp [Table.J,Table.zero,Table.middleRow,flag,hb,hk]
    simp [Table.J,Table.zero,Table.middleRow,flag,hb,hk]
    linarith only [middle_square hg hg' hh (odds s) y,
      mul_nonneg (by linarith : 0 ≤ h) (hz hb)]
  · have hk := mt (hn A ha) hb
    simp [Table.J,Table.zero,Table.middleRow,flag,hb,hk]
    exact le_of_eq (by ring)

def Table.translated (T : Table) (s : ℕ) (V : Edge) (h : ℝ) :=
  bern (p (s+1)) V (fun A => T.zeroTerm s h A (first (p (s+1)) V (T.J s) A))

theorem response_first (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z) (hg : 0 < g)
    (V : Edge) (f : Edge → ℝ) :
    pair z V (first z V f) (response g V f) = energy z V f := by
  rw [parseval hz hz',energy_eq hz hz']
  refine sum_congr rfl fun S hs => ?_
  unfold first
  rw [coeff_spectral hz hz' (mem_powerset.mp hs),coeff_response hz hz' he (mem_powerset.mp hs)]
  split
  · rename_i hd
    rw [factor,hd,pow_one,div_self (neg_ne_zero.mpr hg.ne')]; ring
  · ring

end
end FixT
