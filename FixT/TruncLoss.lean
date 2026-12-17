module

public import FixT.TruncSection

/-! Bounds for the linear and quadratic moments of the loss in a fixed section. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc
noncomputable section

variable {s i j : ℕ} {V : Edge} {T : Table} {r m ε : ℝ}

def lossMean (s : ℕ) (V : Edge) (T : Table) (i : ℕ) :=
  bern (p (s+1)) (V.erase i) (defect s (restrict T i))

def direction (s : ℕ) (V : Edge) (T : Table) (r : ℝ) (j : ℕ) := r*fall s V T j

def relEnergy (s : ℕ) (V : Edge) (T : Table) (r : ℝ) :=
  r^2 * negative (p s) V (Cube.slope (p (s+1)) V (T.J s))

theorem fall_nonneg (s : ℕ) (V : Edge) (T : Table) (j : ℕ) : 0 ≤ fall s V T j :=
  le_max_right ..

theorem up_zero (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hi : i ∈ V) (hp : T.Up V i) : fall s V T i = 0 :=
  max_eq_right (neg_nonpos.mpr (hp.signed hs hu h hi).1)

theorem fall_sq (s : ℕ) (V : Edge) (T : Table) (j : ℕ) :
    fall s V T j ^ 2 = min (Cube.slope (p (s+1)) V (T.J s) j) 0 ^ 2 := by
  unfold fall
  rw [show max (-Cube.slope (p (s+1)) V (T.J s) j) 0 =
    -min (Cube.slope (p (s+1)) V (T.J s) j) 0 by grind,neg_sq]

theorem direction_energy (hf : fall s V T i = 0) (hi : i ∈ V) (r : ℝ) :
    variance (p s) (V.erase i) (direction s V T r) = relEnergy s V T r := by
  rw [variance,relEnergy,negative,show
    ∑ j ∈ V.erase i, direction s V T r j ^ 2 = ∑ j ∈ V, direction s V T r j ^ 2 by
    rw [sum_erase_eq_sub hi]; simp [direction,hf]]
  simp only [direction,mul_pow,← mul_sum,fall_sq]
  ring

theorem restrict_nested (hi : i ∈ V) (h : Below V T.K T.B) :
    Below (V.erase i) (restrict T i).K (restrict T i).B :=
  fun A ha => h (insert i A) (insert_subset hi (ha.trans (erase_subset ..)))

theorem loss_second (hs : 3 ≤ s) (hi : i ∈ V) (hn : Below V T.K T.B) :
    bern (p (s+1)) (V.erase i) (fun A => defect s (restrict T i) A ^ 2) =
    lossMean s V T i - baseMass s * x (s+1) * prob (s+1) (V.erase i) (restrict T i).middleRow := by
  rw [lossMean,prob,← bern_mul,← bern_sub]
  exact bern_congr fun A ha => (defect_values hs (restrict_nested hi hn) ha).2.1

theorem loss_upper (hs : 3 ≤ s) (hi : i ∈ V) (hn : Below V T.K T.B) :
    lossMean s V T i ≤ (1-x s)*(1-T.meanJ s V-Cube.slope (p (s+1)) V (T.J s) i) := by
  obtain ⟨hp,hp',_⟩ := conditional_bias hs
  have hs' : T.meanJ s V + Cube.slope (p (s+1)) V (T.J s) i =
      bern (p (s+1)) (V.erase i) ((restrict T i).J s) := by
    rw [Table.meanJ,Cube.slope]
    conv_lhs => lhs; rw [← insert_erase hi,bern_insert (notMem_erase _ _)]
    rw [← bern_mul,← bern_add]
    apply bern_congr
    intro A _
    change _ + _ * (T.J s (insert i A)-T.J s A) = T.J s (insert i A)
    ring
  rw [sub_sub,hs']
  conv_rhs => rhs; rw [← bern_one (p (s+1)) (V.erase i),← bern_sub]
  rw [← bern_mul]
  exact bern_le hp.le hp'.le fun A ha => (defect_values hs (restrict_nested hi hn) ha).2.2

theorem loss_linear (hs : 3 ≤ s) (hu : Upper s) (h : Standard (s+1) V T)
    (hi : i ∈ V) (hC : odds s ≤ odds (s+1)) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : fall s V T i = 0) (herr : ∑ j ∈ V.erase i, error s V T i j ^ 2 ≤ ε^2) (hε : 0 ≤ ε) :
    let g := p s
    let v := relEnergy s V T r
    let W := V.erase i
    baseMass s * (v - Real.sqrt (g*v)*ε) ≤
      pair (p (s+1)) W (lin g W (direction s V T r)) (defect s (restrict T i)) := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  let b := baseMass s
  let g := p s
  let z := p (s+1)
  let W := V.erase i
  let X := direction s V T r
  let F := defect s (restrict T i)
  let D := error s V T i
  let v := relEnergy s V T r
  have hb : 0 < b := (LogComparison.group_pos hs).2
  have point (j : ℕ) (hj : j ∈ W) :
      b*g*(X j^2-X j*D j) ≤ z*(X j*bern z (W.erase j) (diff j F)) := by
    have hX : 0 ≤ X j := mul_nonneg hr (fall_nonneg ..)
    have hX' : X j ≤ fall s V T j := mul_le_of_le_one_left (fall_nonneg ..) hr'
    have heq : z*bern z (W.erase j) (diff j F) =
        b*g*(-Cube.slope z W ((restrict T i).tilt (odds (s+1))) j) := by
      have hed : diff j F = fun A => -b * diff j ((restrict T i).tilt (odds (s+1))) A := by
        funext A
        unfold F defect diff b
        ring
      rw [hed,bern_mul,Cube.slope]
      unfold g z
      linear_combination b * bern (p (s+1)) (W.erase j)
        (diff j ((restrict T i).tilt (odds (s+1)))) * he
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    rcases h.unate j hj' with hup|hdown
    · have hx0 : X j = 0 := by unfold X direction;rw [up_zero hs hu h hj' hup,mul_zero]
      simp [hx0]
    have hpair := section_bound hs hi hj' hne.symm hdown hC
    have hmul := mul_le_mul_of_nonneg_left
      (le_trans (sub_le_sub hX' (le_refl _)) hpair)
      (show 0 ≤ b*g*X j from mul_nonneg (mul_nonneg hb.le hg.le) hX)
    unfold D z W at *
    linarith only [hmul,congrArg (fun y => X j*y) heq]
  have hx := sum_le_sum (s := W) point
  rw [← mul_sum,← mul_sum,sum_sub_distrib] at hx
  have hv : g*(∑ j ∈ W, X j^2) = v := direction_energy hf hi r
  have hcs := sum_mul_sq_le_sq_mul_sq W X D
  have hev : g*(∑ j ∈ W, X j*D j) ≤ Real.sqrt (g*v)*ε := by
    have hn : 0 ≤ g*v := by
      rw [← hv]
      exact mul_nonneg hg.le (mul_nonneg hg.le (sum_nonneg fun _ _ => sq_nonneg _))
    have hh : (g*(∑ j ∈ W, X j*D j))^2 ≤ (Real.sqrt (g*v)*ε)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hn,← hv]
      exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left herr
        (sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg _)).trans_eq (by ring)
    exact (le_abs_self _).trans ((sq_le_sq.mp hh).trans_eq (abs_of_nonneg (by positivity)))
  dsimp only
  rw [lin_integrate hz hz' he]
  apply le_trans _ hx
  change b*(v - Real.sqrt (g*v)*ε) ≤ _
  linarith only [congrArg (fun y => b*y) hv,mul_le_mul_of_nonneg_left hev hb.le]

end
end FixT.Trunc
