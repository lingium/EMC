module

public import FixT.ShiftSquare

/-! The shifted variance inequality in finite dimension. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {T : Table} {V : Edge} {s : ℕ} {h : ℝ}

def Table.mixed (T : Table) (s : ℕ) (V : Edge) :=
  pair (p (s+1)) V (first (p (s+1)) V (T.J s)) (fun A => T.J s A * T.Z s V A)

theorem shifted_variance (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) (hh : 1 ≤ h) :
    let g := p s
    let C := odds s
    let a := prob (s+1) V T.middleRow
    let v := T.linearEnergy s V
    (1+g)*(2*h*v - h^2*(1+C)*prob (s+1) V T.zero) +
      (1/g-g)*T.meanJ s V*(v+2*h*a) +
      ((1+g)-g*(1+g)/(4*h)*(1+C))*T.translated s V h ≤
      (1+g*C)*v - T.mixed s V + a*(g*(1+g)*h/4 + shiftPenalty g C h) := by
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  let z := p (s+1)
  let g := p s
  let C := odds s
  let J := T.J s
  let Y := first z V J
  let Z := T.Z s V
  let μ := (g-1/g)*T.meanJ s V
  let L := g*(1+g)/(4*h)
  let G := fun A => T.shiftTerm s h A (Y A)
  let D := fun A => flag (T.zero A)
  let M := fun A => flag (T.middleRow A)
  let R := fun A => T.zeroTerm s h A (Y A)
  let U := fun A => (1+g)*Y A - g*J A + μ
  let W := fun A => G A - h*J A + h
  have hav : bern z V (fun A => ((1+g)-L*(1+C))*R A - (1+g)*h^2*(1+C)*D A +
        (μ+g*C-2*h*(1+g))*((1-J A)*Y A) - (2*h*μ+g*(1+g)*h/4+shiftPenalty g C h)*M A +
        Y A*(J A*Z A)) ≤
      bern z V (fun A => Y A * Z A + (G A * U A - L * W A ^ 2 - G A * Z A)) :=
    bern_le hz.le hz'.le fun A ha =>
      shift_point hs hh ht.nested ha (Y A) (Z A) μ (z_nonneg hs hu ht.legal ht.nested ha)
  have hn : bern z V (fun A => (1-J A)*Y A) = -T.linearEnergy s V := by
    simp only [sub_mul,one_mul,bern_sub]
    change bern z V Y - pair z V J Y = _
    rw [pair_comm,show bern z V Y = 0 from first_zero hz hz' ..,
      show pair z V Y J = T.linearEnergy s V from first_inner hz hz' ..,zero_sub]
  have hy : bern z V (fun A => Y A * Z A) = T.linearEnergy s V :=
    response_first hz hz' he hg V J
  have hr : bern z V (fun A => G A * U A - L * W A ^ 2 - G A * Z A) ≤ 0 := by
    rw [bern_sub,bern_sub,bern_mul,sub_nonpos]
    simp only [sq]
    exact shift_energy hz hz' he hg hg' (by linarith : 0 < h) V J G
  rw [bern_add z V _ (fun A => G A * U A - L * W A ^ 2 - G A * Z A),hy] at hav
  rw [bern_add,bern_sub,bern_add,bern_sub,bern_mul,bern_mul,bern_mul,bern_mul,hn] at hav
  have hab := hav.trans (add_le_of_nonpos_right hr)
  change ((1+g)-L*(1+C))*T.translated s V h - (1+g)*h^2*(1+C)*prob (s+1) V T.zero +
      (μ+g*C-2*h*(1+g))*(-T.linearEnergy s V) -
      (2*h*μ+g*(1+g)*h/4+shiftPenalty g C h)*prob (s+1) V T.middleRow +
      T.mixed s V ≤ T.linearEnergy s V at hab
  dsimp only [μ,L,g,C] at hab
  dsimp only
  linarith only [hab]

end
end FixT
