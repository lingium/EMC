module

public import FixT.Weighted
public import FixT.ConditionalLinear

/-! The two squares are expanded together so that they need only one
spectral upper bound. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Quartic.Params
noncomputable section

variable {P : Params} {T : Table} {V : Edge} {s : ℕ}

def atRow (P : Params) (T : Table) (s : ℕ) (V : Edge) (W : Edge → ℝ) (X : Edge) :=
  P.poly (W X) (T.Z s V X) (T.J s X) (flag (T.B X)) (flag (T.K X)) (flag (T.middleRow X))

def extra (P : Params) (T : Table) (s : ℕ) (V : Edge) (X : Edge) :=
  flag (T.K X) * P.penalty (T.Z s V X)

theorem row_nonneg (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hv : P.Valid) (hc : P.C = odds s) (W : Edge → ℝ) (X : Edge) (hx : X ⊆ V) :
    -P.extra T s V X ≤ P.atRow T s V W X := by
  unfold extra atRow
  by_cases hk : T.K X
  · have hb := ht.nested X hx hk
    have hJ : T.J s X = 1 := by simp [Table.J,Table.zero,flag,hk,hb]
    have hm : ¬T.middleRow X := fun h => h.2 hk
    rw [flag_of _ hk,one_mul,hJ,flag_of _ hb,flag_not _ hm]
    exact hv.upper _ (z_nonneg hs hu ht.legal ht.nested hx hb)
  rw [flag_not _ hk,zero_mul,neg_zero]
  by_cases hb : T.B X
  · have hJ : T.J s X = 0 := by simp [Table.J,Table.zero,flag,hk,hb]
    rw [hJ,flag_of _ hb,flag_of _ (show T.middleRow X from ⟨hb,hk⟩)]
    exact hv.middle _ (z_nonneg hs hu ht.legal ht.nested hx hb)
  have hJ : T.J s X = -P.C := by simp [Table.J,Table.zero,flag,hk,hb,hc]
  have hm : ¬ T.middleRow X := fun h => hb h.1
  rw [hJ,flag_not _ hb,flag_not _ hm]
  have hΩ := hv.noise
  simp only [poly,mul_zero,zero_mul,sub_zero,add_zero,add_neg_cancel]
  positivity

def tiltJ (P : Params) (T : Table) (s : ℕ) (X : Edge) :=
  T.J s X + P.θ*(1-P.g)*flag (T.middleRow X)

theorem expand (P : Params) (w z J B K M : ℝ) :
    P.poly w z J B K M =
      P.α^2*(1-B) + P.K*K + P.M*M + (2*P.α+P.g*(1-P.g)*P.C)*z +
      (1+P.Ω)*(z*z + P.g*(1-P.g)*(J*z)) + (P.Ω*P.H^2)*(J*J) +
      (2*P.β-P.lambda*P.C-2*P.Ω*P.A)*(w*z) + (P.h-2*P.Ω*P.A*P.H)*(w*J) +
      (2*P.α*P.β+P.C*P.h)*w +
      (P.β^2+2*P.δ*(P.α+P.g*P.C)+P.Ω*P.A^2)*w^2 +
      P.κ*(w^2*(P.C+J)) + 2*P.δ*(w^2*z + P.g*(w^2*J)) + 2*P.β*P.δ*w^3 + P.δ^2*w^4 -
      P.lambda*(w*((J+P.θ*(1-P.g)*M)*z)) - P.sM*(w*M) := by
  unfold poly H f
  ring

def quadraticMean (P : Params) (T : Table) (s : ℕ) (V : Edge) :=
  let z := p (s+1)
  let Z := T.Z s V
  pair z V Z Z + P.g*(1-P.g)*pair z V (T.J s) Z

def constants (P : Params) (T : Table) (s : ℕ) (V : Edge) :=
  P.α^2*prob (s+1) V T.zero + P.K*prob (s+1) V T.K + P.M*prob (s+1) V T.middleRow +
  (2*P.α+P.g*(1-P.g)*P.C)*bern (p (s+1)) V (T.Z s V) +
  (1+P.Ω)*P.quadraticMean T s V + (P.Ω*P.H^2)*T.secondMoment s V

def cost (P : Params) (T : Table) (s : ℕ) (V : Edge) (X : Edge) :=
  P.lambda*(P.tiltJ T s X * T.Z s V X) + P.sM*flag (T.middleRow X)

set_option maxHeartbeats 800000 in
theorem mean_expansion (P : Params) (T : Table) (V : Edge) (W : Edge → ℝ) (s : ℕ) :
    let z := p (s+1)
    let Z := T.Z s V
    let J := T.J s
    let W₂ := fun A => W A ^ 2
    bern z V (P.atRow T s V W) =
      P.constants T s V +
      (2*P.β-P.lambda*P.C-2*P.Ω*P.A)*pair z V W Z +
      (P.h-2*P.Ω*P.A*P.H)*pair z V W J + (2*P.α*P.β+P.C*P.h)*bern z V W +
      (P.β^2+2*P.δ*(P.α+P.g*P.C)+P.Ω*P.A^2)*bern z V W₂ +
      P.κ*pair z V W₂ (fun A => P.C+J A) +
      2*P.δ*(pair z V W₂ Z + P.g*pair z V W₂ J) +
      2*P.β*P.δ*bern z V (fun A => W A ^ 3) +
      P.δ^2*bern z V (fun A => W A ^ 4) - pair z V W (P.cost T s V) := by
  dsimp only
  have he (X : Edge) : W X * P.cost T s V X =
      P.lambda*(W X*(P.tiltJ T s X * T.Z s V X)) + P.sM*(W X * flag (T.middleRow X)) := by
    unfold cost; ring
  unfold atRow constants
  rw [Table.zero_mass]
  simp only [expand,quadraticMean,Table.secondMoment,pair,he,bern_add,
    bern_sub,bern_mul,bern_one,prob,tiltJ]
  ring

end
end FixT.Quartic.Params
