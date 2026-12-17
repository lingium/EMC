module

public import FixT.LightRows

/-! For four colours all quantities are rational. -/

@[expose] public section

namespace FixT.Light
open Data

set_option maxHeartbeats 6000000 in
theorem four : (input 3).geometry ∧ (input 3).prices ∧ (input 3).corners := by
  norm_num [geometry,prices,corners,corner,score,constant,coefficient,price,probe,bx,
    kP,kN,N,L,b₂,χ,ah,cut,ξ,ζ,E,V,ε,ρ,Data.x,denom,loss,disc₀,disc₁,B₀,B₁,bS,
    F₀,F₁,reduced,J,K,h₀,Data.h,b₀,b₁,T,R₀,R₁,v₀,v₁,Data.d,Data.D,Data.t,
    Data.k,ω,κ,j,Data.slope,φ,lam,O,l,Z,A,H,Q,R,u,α,β,δ,input,p,rho,baseMass,odds,FixT.x,q,
    min_def]

theorem valid_numbers {s : ℕ} (hs : 3 ≤ s) :
    (input s).geometry ∧ (input s).prices ∧ (input s).corners := by
  rcases hs.eq_or_lt with he | he
  · subst s; exact four
  obtain ⟨ha,hb,_,hc⟩ := checked he
  exact ⟨ha,hb,hc⟩

end FixT.Light
