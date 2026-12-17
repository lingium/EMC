module

public import FixT.TruncExpectation
public import FixT.Sign

/-! Cost of moving the second square on the high level of a legal table. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc
noncomputable section

def ridge (g : ℝ) := 1+g*(1-g)/2

def middleResidual (z g : ℝ) (V : Edge) (M : Edge → Prop) (A : Edge) :=
  disjointAvg g V (fun B => flag (M B)) A + (g*(1-g)/2)*flag (M A) -
    ridge g * bern z V (fun B => flag (M B))

variable {V A : Edge} {T : Table} {s : ℕ} {z g a U k : ℝ}

theorem residual_square (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (V : Edge) (M : Edge → Prop) :
    let a := bern z V (fun B => flag (M B))
    bern z V (fun A => middleResidual z g V M A ^ 2) ≤ (g*(1+g)/2)^2*a*(1-a) := by
  let f := fun B => flag (M B)
  let H := middleResidual z g V M
  have hf : Cube.variance z V f = bern z V f * (1-bern z V f) := by
    have hh : pair z V f f = bern z V f :=
      bern_congr fun A _ => by by_cases h : M A <;> simp [f,h,flag]
    rw [Cube.variance,hh]; ring
  have hc (S : Edge) (hs : S ⊆ V) :
      coeff z V H S = ((-g)^#S + g*(1-g)/2)*coeff z V f S -
        (if S = ∅ then ridge g * bern z V f else 0) := by
    unfold H middleResidual f
    rw [coeff_sub,coeff_add,coeff_disjoint hz hz' he hs,coeff_mul,coeff_const hs]
    ring
  have h₀ : coeff z V H ∅ = 0 := by
    rw [hc ∅ (empty_subset _),coeff_empty,ite_eq_left rfl,card_empty,pow_zero,ridge]; ring
  have hvar : bern z V (fun A => H A ^ 2) = Cube.variance z V H := by
    rw [Cube.variance,← coeff_empty z V H,h₀]
    simp [pair,sq]
  change bern z V (fun A => H A ^ 2) ≤ (g*(1+g)/2)^2 * bern z V f * (1-bern z V f)
  rw [hvar,mul_assoc,← hf,variance_expansion hz hz',variance_expansion hz hz',mul_sum]
  apply sum_le_sum
  intro S hs
  obtain ⟨hne,hsub⟩ := mem_erase.mp hs
  obtain ⟨hl,hu⟩ := eigen_range hg hg' #S (card_pos.mpr (nonempty_iff_ne_empty.mpr hne))
  rw [hc S (mem_powerset.mp hsub),ite_eq_right hne,sub_zero,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact sq_le_sq.mpr ((abs_le.mpr ⟨by linarith,by linarith⟩ :
    |(-g)^#S + g*(1-g)/2| ≤ g*(1+g)/2).trans (le_abs_self _))

theorem middle_on_high (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (ha : A ⊆ V) (hk : T.K A) :
    ridge (p s) * prob (s+1) V T.middleRow +
      middleResidual (p (s+1)) (p s) V T.middleRow A ≤ T.Z s V A := by
  have hm : ¬T.middleRow A := fun hm => hm.2 hk
  rw [middleResidual,flag_not _ hm,mul_zero,add_zero,prob,add_sub_cancel]
  apply le_trans _ (z_upgrade hs hu h.legal h.nested ha hk)
  obtain ⟨_,_,_,hg,hg'⟩ := conditional_bias hs
  apply bern_le hg.le hg'
  intro B _
  exact le_add_of_nonneg_right (mul_nonneg (odds_pos hs).le (flag_nonneg _))

private theorem shortfall (hU : 0 < U) (ha : 0 < a) (hk : 0 < ridge g-k*U)
    {Z R : ℝ} (hh : ridge g*a+R ≤ Z) :
    max (k*a-U⁻¹*Z) 0 ≤ (4*U*((ridge g-k*U)*a))⁻¹ * R^2 := by
  have hp : 0 < 4*U*((ridge g-k*U)*a) := by positivity
  refine max_le ?_ (by positivity)
  rw [le_inv_mul_iff₀ hp]
  have he : U*(k*a-U⁻¹*Z) = k*U*a-Z := by field_simp
  linarith only [congrArg (fun x => 4*((ridge g-k*U)*a)*x) he,
    mul_le_mul_of_nonneg_left hh (mul_pos hk ha).le,sq_nonneg (R+2*((ridge g-k*U)*a))]

theorem f_on_low (hs : 3 ≤ s) (hn : Below V T.K T.B) (ha : A ⊆ V)
    (hb : ¬T.B A) : T.F s A = 0 := by
  rw [F_eq hs,Table.J,flag_not _ (mt (hn A ha) hb),flag_of _ (show T.zero A from hb)]
  ring

theorem f_on_middle (hb : T.B A) (hk : ¬T.K A) (s : ℕ) : T.F s A = x s := by
  simp [Table.F,Table.J,Table.zero,flag,hb,hk]

theorem f_on_high (hn : Below V T.K T.B) (ha : A ⊆ V) (hk : T.K A) (s : ℕ) :
    T.F s A = 1 := by
  simp [Table.F,Table.J,Table.zero,flag,hn A ha hk,hk]

def shiftCost (g c U k a : ℝ) :=
  g^2*(1+g)^2*(1-a)/(16*U*(ridge g-k*U)) + (1-c)*a*(k*a)

theorem shift_expectation (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hU : 0 < U) (hk : 0 ≤ k) (hgap : 0 < ridge (p s) - k*U) :
    let a := prob (s+1) V T.middleRow
    bern (p (s+1)) V (fun A => T.F s A * max (k*a - scaledZ T s V U A) 0) ≤
      shiftCost (p s) (1-x s) U k a := by
  intro a
  let g := p s
  let z := p (s+1)
  let R := middleResidual z g V T.middleRow
  let c := (4*U*((ridge g - k*U)*a))⁻¹
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  obtain ⟨ha,ha'⟩ : 0 ≤ a ∧ a ≤ 1 := prob_bounds (by omega : 3 ≤ s+1) V T.middleRow
  have hx : 0 ≤ x s := by linarith [(phase_bounds hs).1]
  have hc : 0 ≤ c := by unfold c g; positivity
  have hm : bern z V (fun A => T.F s A * max (k*a - scaledZ T s V U A) 0) ≤
      bern z V (fun A => c*(R A)^2 + x s*(k*a)*flag (T.middleRow A)) := by
    apply bern_le hz.le hz'.le
    intro A hA
    by_cases hb : T.B A
    · have hzA : 0 ≤ scaledZ T s V U A :=
        mul_nonneg (by positivity) (z_nonneg hs hu h.legal h.nested hA hb)
      by_cases hK : T.K A
      · rw [f_on_high h.nested hA hK,one_mul]
        apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (flag_nonneg _))
        rcases ha.eq_or_lt with h0|hp
        · rw [← h0,mul_zero,max_eq_right (by linarith)]
          exact mul_nonneg hc (sq_nonneg _)
        exact shortfall hU hp hgap (middle_on_high hs hu h hA hK)
      rw [f_on_middle hb hK,flag_of _ (show T.middleRow A from ⟨hb,hK⟩),mul_one]
      exact le_add_of_nonneg_of_le (mul_nonneg hc (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hzA) (mul_nonneg hk ha)) hx)
    rw [f_on_low hs h.nested hA hb,zero_mul]
    exact add_nonneg (mul_nonneg hc (sq_nonneg _)) (mul_nonneg (by positivity) (flag_nonneg _))
  rw [bern_add,bern_mul,bern_mul] at hm
  have hr : bern z V (fun A => R A ^ 2) ≤ (g*(1+g)/2)^2*a*(1-a) :=
    residual_square hz hz' he hg.le hg' _ _
  refine hm.trans ?_
  change c*bern z V (fun A => R A ^ 2) + x s*(k*a)*a ≤ shiftCost g (1-x s) U k a
  refine (add_le_add (mul_le_mul_of_nonneg_left hr hc) le_rfl).trans ?_
  unfold shiftCost c g
  rcases ha.eq_or_lt with h0|hp
  · rw [← h0]
    simp only [mul_zero,zero_mul,add_zero,sub_zero]
    positivity
  exact le_of_eq (by field_simp;ring)

end
end FixT.Trunc
