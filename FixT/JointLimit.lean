module

public import FixT.Joint

/-! Pass once to the limit in the marked-section score and recover the
coefficient of v used in the three-variable quadratic. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

namespace Cap

def Z (g b C ρ a β η : ℝ) :=
  let Q := 1+g
  let u := 1-g
  let d := 1-g^2
  let m := β+C*η
  let l := 1-a
  let k := (1-b)*l-β
  let j := a-η-g*β
  let V := C-(C-1)*g*ρ
  C*m+d*(Q*η*((1+C)*k-u*C*m)+j*((1+C)*k+(Q*C+u)*β)) -
    u*g^2*C^2*η-g*jointVar g C k (Q*β) (Q*η) j+(C*ρ-g^2*V)*l+g*ρ^2*l^2

theorem Z_identity (g b C ρ a β η : ℝ) :
    (1+g)*Z g b C ρ a β η =
      jointFloor g C (β+C*η) ((1-b)*(1-a)-β) ((1+g)*β) ((1+g)*η) (a-η-g*β) +
      (1+g)*((C*ρ-g^2*(C-(C-1)*g*ρ))*(1-a)+g*(ρ*(1-a))^2) := by
  unfold Z jointFloor
  ring

theorem joint_limit (g C : ℝ) {m k e h j : ℕ → ℝ} {m' k' e' h' j' : ℝ}
    (hm : Converges m m') (hk : Converges k k') (he : Converges e e') (hh : Converges h h')
    (hj : Converges j j') :
    Converges (fun n => jointFloor g C (m n) (k n) (e n) (h n) (j n))
      (jointFloor g C m' k' e' h' j') := by
  have hvar (a b c d : ℝ) : Converges (fun n => variance (k n) (e n) (h n) (j n) a b c d)
      (variance k' e' h' j' a b c d) :=
    ((((hk.mul_const (a^2)).add (he.mul_const (b^2))).add (hh.mul_const (c^2))).add
      (hj.mul_const (d^2))).sub
      (((((hk.mul_const a).add (he.mul_const b)).add (hh.mul_const c)).add (hj.mul_const d)).pow 2)
  let Q := 1+g
  let u := 1-g
  let M := Q*(1+C)
  have hv := ((hvar (5*M) (-6*u*C-Q*C-u) (18-6*u*C^2) (-6)).add
    ((hvar M (Q*C+u) 2 6).const_mul 19)).div_const 456
  have h₁ := (((hk.const_mul M).sub (he.const_mul (u*C))).sub (hh.const_mul (u*C^2))).mul hh
  have h₂ := ((hk.const_mul M).add (he.const_mul (Q*C+u))).mul hj
  exact (((hm.const_mul (Q*C)).add ((h₁.add h₂).const_mul (1-g^2))).sub
    (hh.const_mul (g^2*u*C^2))).sub (hv.const_mul (g*Q))

end Cap

namespace Chain.Peak
variable {s : ℕ} {b : Chain s} (k : Peak b)

theorem score_z (hs : 3 ≤ s) (hu : Upper s) :
    Cap.Z (p s) (baseMass s) (odds s) (rho s) b.a k.β k.η ≤ (1-p s^2)*b.v := by
  let g := p s
  let C := odds s
  let z := p (s+1)
  let W := fun n => (b.V n).erase (k.idx n)
  have hk : Converges (fun n => bern z (W n) ((b.T n).keep (k.idx n)))
      (x (s+1)*b.ell-k.β) := (b.levels.1.sub k.high).congr'
        (k.marked.mono fun _ h => (h.2.1.keep_mean hs h.1).symm)
  have he : Converges (fun n => bern z (W n) ((b.T n).falls (k.idx n))) ((1+g)*k.β) :=
    (k.high.const_mul (1+g)).congr' (Eventually.of_forall fun n => (Table.falls_mean hs ..).symm)
  have hh : Converges (fun n => bern z (W n) ((b.T n).dies (k.idx n))) ((1+g)*k.η) :=
    (k.low.const_mul (1+g)).congr' (Eventually.of_forall fun n => (Table.dies_mean hs ..).symm)
  have hj : Converges (fun n => bern z (W n) ((b.T n).sameMid (k.idx n))) (b.a-k.η-g*k.β) :=
    ((b.middle_limit.sub k.low).sub (k.high.const_mul g)).congr'
      (k.marked.mono fun n h => (h.2.1.same_mean hs (b.standard n) h.1).symm)
  have hlim := Cap.joint_limit g C (b.peak_limit hs).1 hk he hh hj
  obtain ⟨f,hf,hup⟩ := b.score_limit_bound hs
  have hp : 0 < 1+g := by have : 0 < g := (probs hs).1; positivity
  have h := le_of_tendsto_of_tendsto hlim (hf.const_mul (1+g)) (k.marked.mono fun n h => by
    dsimp only
    rw [h.2.2]
    exact (Table.joint_estimate hs hu (b.standard n) h.1 h.2.1).trans
      (mul_le_mul_of_nonneg_left (hup n) hp.le))
  apply (mul_le_mul_iff_right₀ (show 0 < 1+p s from hp)).mp
  rw [Cap.Z_identity]
  dsimp only [g,C,scoreCeiling,ell] at h
  rw [k.identity hs,show x (s+1) = 1-baseMass s by simp [baseMass,x],(C_param hs).1] at h
  have heq : odds s-(odds s-1)*(p s*rho s) = odds s-(odds s-1)*p s*rho s := by ring
  rw [heq] at h
  linarith only [h]

end Chain.Peak
end
end FixT
