module

public import FixT.HeavyRows

/-! At four colours all endpoints and the breakpoint are rational. -/

@[expose] public section
namespace FixT.Heavy
noncomputable section
open Data

set_option maxHeartbeats 6000000 in
theorem four_tests :
    (input 3).geometry ∧ (input 3).negTests ∧ (input 3).posTests ∧ (input 3).corners := by
  norm_num [geometry,negTests,posTests,corners,endTest,principal,E₀,E₁,coef,extraCost,Fk,
    floorCost,charge,room,CJ,Data.I,Bp,Dp,Np,rs,offset,A₁,A₂,avg,endGap,posGap,
    B₁,B₀,F₁,F₀,D₁,D₀,L₁,T,Rt,St,J,K,h₀,h,R₀,R₁,k,U,price,pbase,dp,p0,p1,
    kP,kN,L,N,b₂,δ,r,sM,lam,j,α,β,eta,aHat,aH,aL,cut,ξ,Δ,vL,wH,V,Data.x,eps,ρ₀,d,
    Q,R,A,H,u,input,baseMass,odds,rho,FixT.x,p,q]

theorem tests {s : ℕ} (hs : 3 ≤ s) :
    (input s).geometry ∧ (input s).negTests ∧ (input s).posTests ∧ (input s).corners := by
  rcases hs.eq_or_lt with h | h
  · subst s; exact four_tests
  exact ⟨(many_tests h).1,(many_tests h).2.1,(many_tests h).2.2.1,(many_tests h).2.2.2.2.2⟩

theorem low_four (a : ℝ) :
    let W := input 3
    W.kP+W.sM+W.L*W.Z a ≤ W.price a ∧ W.kP+W.L*W.cut+W.sM*W.Z a/W.cut ≤ W.price a := by
  norm_num [input,aL,aH,sM,L,cut,kP,b₂,Q,u,δ,β,Z,price,pbase,dp,p0,p1,p] at *
  rcases le_total (a-1/12) (3/16) with hh|hh
  · rw [min_eq_left hh];constructor <;> linarith
  rw [min_eq_right hh];constructor <;> linarith

end
end FixT.Heavy
