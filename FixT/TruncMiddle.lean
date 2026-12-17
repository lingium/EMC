module

public import FixT.TruncMixedChecks

/-! Convexity in the middle mass via the exact cubic slope between the
endpoints 0 and 1/10. -/

@[expose] public section
namespace FixT.Trunc.Many.Mix
noncomputable section

variable (P : Mix)

def d := P.α*(31/50)
def e := P.d*P.ω
def changeA := P.g*(P.α*P.li)^2*(31/50)
def charge₂ (r : ℝ) :=
  P.d^2 - P.e*2*(2/5)*P.ρ*P.ui + (P.e^2*P.g-P.d^2)*P.bₐ 0 +
    (2*r*P.d-2*P.B 0 r*P.e*P.g)*P.c*P.ε +
    P.a₁ 0 r*(1-P.c)*(31/50) - P.changeA*P.a₂ 0 +
    P.g*(4/25)*P.ui^2*(P.R^2-P.u*P.R*P.ε-P.g*P.ε^2)
def charge₃ := (P.e^2*P.g-P.d^2)*P.c*P.ε + P.changeA*(1-P.c)*(31/50)
def secant (a r : ℝ) := P.charge₂ r+(1/10+a)*P.charge₃
def cert : Prop :=
  0 < P.secant 0 (31/200) ∧ 0 < P.secant 0 (67/100) ∧
  0 < P.secant (1/10) (31/200) ∧ 0 < P.secant (1/10) (67/100)

theorem secant_bound (hc : P.cert) {a r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hr : 31/200 ≤ r) (hr' : r ≤ 67/100) : 0 ≤ P.secant a r := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hc
  have hb (v : ℝ) (hl : 0 < P.secant v (31/200)) (hu : 0 < P.secant v (67/100)) :
      -P.secant v r ≤ 0 := by
    refine (endpoints (f := fun x => -P.secant v x) hr hr' ?_).trans
      (max_le (neg_nonpos.mpr hl.le) (neg_nonpos.mpr hu.le))
    unfold secant charge₂ B a₁ m r'
    exact le_of_eq (by ring)
  refine neg_nonpos.mp ((endpoints (f := fun x => -P.secant x r) ha ha' ?_).trans
    (max_le (hb _ h₀ h₁) (hb _ h₂ h₃)))
  unfold secant
  exact le_of_eq (by ring)

theorem secant_identity (y r a n : ℝ) :
    (1-10*a)*P.raw y r 0 n + 10*a*P.raw y r (1/10) n - P.raw y r a n =
      a*(1/10-a)*P.secant a r := by
  have h₁ (x : ℝ) : P.r' x r = r-P.d*x := rfl
  have h₂ (x : ℝ) : P.B x r = P.B 0 r-P.e*x := by unfold B r' e d;ring
  have h₃ (x : ℝ) : P.bₐ x = P.bₐ 0 + P.c*P.ε*x := by unfold bₐ;ring
  have h₄ (x : ℝ) : P.a₁ x r = P.a₁ 0 r + P.changeA*x := by unfold a₁ changeA;ring
  have h₅ (x : ℝ) : P.a₂ x = P.a₂ 0*(1-x)+(1-P.c)*(31/50)*x^2 := by unfold a₂;ring
  unfold raw X Y L R₂ secant charge₂ charge₃
  rw [h₂ a,h₂ (1/10),h₁ a,h₁ (1/10),h₁ 0,h₃ a,h₃ (1/10),h₄ a,h₄ (1/10),h₅ a,h₅ (1/10)]
  ring

theorem chord (hc : P.cert) {a r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hr : 31/200 ≤ r) (hr' : r ≤ 67/100) (y n : ℝ) :
    P.raw y r a n ≤ (1-10*a)*P.raw y r 0 n + 10*a*P.raw y r (1/10) n :=
  sub_nonneg.mp ((mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha'))
    (P.secant_bound hc ha ha' hr hr')).trans_eq (P.secant_identity y r a n).symm)

end
end FixT.Trunc.Many.Mix
