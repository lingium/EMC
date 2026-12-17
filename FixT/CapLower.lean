module

public import FixT.CenteredResidual

/-! The zero-section square and the one-section boundary square.
A single quadratic completion handles vanishing boundary mass as well. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {s i : ℕ} {V : Edge} {T : Table}

def Table.Y (T : Table) (s : ℕ) (V : Edge) := first (p (s+1)) V (T.J s)

theorem Table.Down.linear_step (hs : 3 ≤ s) (hi : i ∈ V) (hd : T.Down V i)
    {A : Edge} (ha : A ⊆ V.erase i) :
    T.Y s V (insert i A) = T.Y s V A - (1+p s)*T.downSize s V i := by
  obtain ⟨hz,hz',he,_⟩ := conditional_bias hs
  have hw : Cube.slope (p (s+1)) V (T.J s) i = -T.downSize s V i := hd.weight (by omega) _
  obtain ⟨h₁,h₂⟩ := lin_parts (notMem_erase i V) ha (Cube.slope (p (s+1)) V (T.J s)) (p s)
  rw [insert_erase hi,hw] at h₁ h₂
  rw [Y,first_eq_lin hz hz' he,h₁,h₂]
  ring

theorem Table.Down.conditional_square (hs : 3 ≤ s) (hi : i ∈ V) (hd : T.Down V i) (h : ℝ) :
    let z := p (s+1)
    let g := p s
    let W := V.erase i
    let m := T.downSize s V i
    (1+odds s)*(g*(m-1/4)*(prob (s+1) V T.zero-g*T.eta (s+1) V i) +
        z*bern z W (fun A => T.dies i A*(T.Y s V (insert i A)+h)^2)) ≤ T.translated s V h := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  have hc := odds_pos hs
  let z := p (s+1)
  let g := p s
  let W := V.erase i
  let m := T.downSize s V i
  let Y := T.Y s V
  have hT : T.translated s V h = (1+odds s)*bern z V (fun A => T.d A*(Y A+h)^2) := by
    rw [translated,← bern_mul]
    exact bern_congr fun _ _ => mul_assoc ..
  dsimp only
  rw [hT,← hd.zero_mean hs hi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  conv_rhs => arg 2; rw [← insert_erase hi]
  rw [bern_insert (notMem_erase i V),prob,← bern_mul,← bern_mul,← bern_add]
  apply bern_le hz.le hz'.le
  intro A ha
  have h₀ : Y (insert i A) = Y A - (1+g)*m := hd.linear_step hs hi ha
  have hh := (hd A (ha.trans (erase_subset ..))).1
  change g*(m-1/4)*T.d A + z*(T.dies i A*(Y (insert i A)+h)^2) ≤
    (1-z)*(T.d A*(Y A+h)^2)+z*(T.d (insert i A)*(Y (insert i A)+h)^2)
  by_cases hb : T.B A
  · by_cases hb' : T.B (insert i A) <;> simp [Table.d,Table.dies,Table.dropLow,Table.zero,flag,hb,hb']
  have hb' := mt hh hb
  simp [Table.d,Table.dies,Table.dropLow,Table.zero,flag,hb,hb',h₀]
  have hg' : (1+g)*z = g := p_mul hs
  linarith only [sq_nonneg (Y A+h-g*m),mul_nonneg hg.le (sq_nonneg (m-1/2)),
    congrArg (fun a => a*((1+g)*m^2-2*m*(Y A+h))) hg']

theorem Table.Down.boundary_square (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) (h : ℝ) :
    let z := p (s+1)
    let q₀ := q (s+1)
    let g := p s
    let η := T.eta (s+1) V i
    let m := T.downSize s V i
    6/5*η*(h-(1+g)*m+T.meanJ s V/g-3/10-3/10*g*(1-(1+g)*η)) -
        g*(T.secondMoment s V-T.linearEnergy s V) ≤
      q₀*bern z (V.erase i) (fun A => T.dies i A*(T.Y s V (insert i A)+h)^2) := by
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  let g := p s
  let z := p (s+1)
  let W := V.erase i
  let H := T.dies i
  let R := residual z g V (T.J s)
  let m := T.downSize s V i
  let η := T.eta (s+1) V i
  let y := h-(1+g)*m+T.meanJ s V/g
  let μ := (1+g)*η
  obtain ⟨hR,hR'⟩ := residual_section hz hz' he hg hg' hi (T.J s)
  have hQ := (probs (show 3 ≤ s+1 by omega)).2.1
  have hq : q (s+1) = 1-z := by unfold z; linarith [(probs (show 3 ≤ s+1 by omega)).2.2]
  have hH : bern z W H = μ := T.dies_mean hs V i
  have hH' : q (s+1)*μ = η := by
    unfold μ
    rw [← mul_assoc,mul_comm (q _),bias_inverse hs,one_mul]
  let F := fun A => H A*(T.Y s V (insert i A)+h)^2
  have hpoint : bern z W (fun A =>
      6/5*(y-3/10)*H A - 6/5*(H A*R A)) ≤ bern z W F := by
    refine bern_le hz.le hz'.le ?_
    intro A ha
    by_cases hA : T.dropLow i A
    · have hz₀ := z_nonneg hs hu ht.legal ht.nested (ha.trans (erase_subset ..)) hA.1
      have hstep : T.Y s V (insert i A) = T.Y s V A - (1+g)*m := hd.linear_step hs hi ha
      have hr : R A = T.Z s V A - T.Y s V A + T.meanJ s V/g := rfl
      unfold F y
      rw [show H A = 1 from flag_of _ hA,hr,hstep]
      linarith only [hz₀,sq_nonneg (T.Y s V A-(1+g)*m+h-3/5)]
    unfold F
    rw [show H A = 0 from flag_not _ hA]
    simp
  have hpair : bern z W (fun A =>
      6/5*g*(H A*R A) - 6/5*g*μ*R A - 9/25*g^2*((1-2*μ)*H A+μ^2)) ≤
      pair z W R R := by
    refine bern_le hz.le hz'.le ?_
    intro A _
    have hsq : H A^2 = H A := by unfold H dies flag; split <;> norm_num
    linarith only [sq_nonneg (R A-3/5*g*(H A-μ)),congrArg (fun a => g^2*a) hsq]
  rw [bern_sub,bern_mul,bern_mul,hH] at hpoint
  rw [bern_sub,bern_sub,bern_mul,bern_mul,bern_mul,bern_add,bern_mul,bern_const,hH,hR] at hpair
  change (1-z)*pair z W R R ≤ g^2*(T.secondMoment s V - T.linearEnergy s V) at hR'
  rw [← hq] at hR'
  change 6/5*η*(y-3/10-3/10*g*(1-μ))-g*(T.secondMoment s V-T.linearEnergy s V) ≤ q (s+1)*bern z W F
  apply (mul_le_mul_iff_right₀ (show 0 < g from hg)).mp
  linarith only [hR',mul_le_mul_of_nonneg_left hpair hQ.le,
    mul_le_mul_of_nonneg_left hpoint (show 0 ≤ g*q (s+1) from mul_nonneg hg.le hQ.le),
    congrArg (fun a => g*(6/5*(y-3/10)-9/25*g*(1-μ))*a) hH']

end
end FixT
