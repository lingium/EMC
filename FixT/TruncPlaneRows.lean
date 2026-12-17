module

public import FixT.TruncPlane

/-! All sixteen edges and sixteen interior curvature checks. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section

def plane (s : ℕ) : Plane :=
  if s = 3 then ⟨p s,672/1000,86305/100000,4977/10000,73207/100000,242/10000⟩
  else if s = 4 then ⟨p s,555/1000,89258/100000,349/1000,682/1000,21/1000⟩
  else if s = 5 then ⟨p s,503/1000,91161/100000,2878/10000,6596/10000,208/10000⟩
  else ⟨p s,453/1000,92491/100000,233/1000,6394/10000,214/10000⟩

open Plane in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 3000 in
theorem plane_checks {s : ℕ} (hs : 3 ≤ s) (hs' : s ≤ 6) : (plane s).checks := by
  rcases (show s=3 ∨ s=4 ∨ s=5 ∨ s=6 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [plane,checks,lineSafe,Gap.safe,check,line,power,polynomial,
      curvature,slopeP,slopeU,base,floorNum,roof,R,L,L₀,L₁,L₂,τ,τ₀,τ₁,a,b,
      tangentA,tangentB,logRatio4,a0,a1,top,cubicCap,bottom,p,
      Gap.A,Gap.B,Gap.C,Gap.D,positiveQuad,expTop,expLo,num,den,min_def]
end
end FixT.Trunc
