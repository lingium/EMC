module

public import FixT.CapLower

/-! The two bounds on the translated square have polynomial limits. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology
namespace FixT
noncomputable section
variable {s : ℕ} {b : Chain s}

def capLeft (s : ℕ) (m η d μ r v : ℝ) :=
  let g := p s
  let C := odds s
  let h := 5/4+capB s m/2
  g*(1+C)*((m-1/4)*(d-g*η)+6/5*η*(h-(1+g)*m+μ/g-3/10-3/10*g*(1-(1+g)*η))-g*(r-v))

theorem Table.cap_lower {V : Edge} {T : Table} {i : ℕ} (hs : 3 ≤ s) (hu : Upper s)
    (ht : Standard (s+1) V T) (hi : i ∈ V) (hd : T.Down V i) :
    capLeft s (T.downSize s V i) (T.eta (s+1) V i) (prob (s+1) V T.zero)
      (T.meanJ s V) (T.secondMoment s V) (T.linearEnergy s V) ≤
      T.translated s V (5/4+capB s (T.downSize s V i)/2) := by
  let h := 5/4+capB s (T.downSize s V i)/2
  have h₁ := hd.conditional_square hs hi h
  have h₂ := hd.boundary_square hs hu ht hi h
  dsimp only at h₁ h₂
  have hp := (probs hs).1
  have hc := odds_pos hs
  apply le_trans _ h₁
  unfold capLeft
  nth_rw 1 [← p_relation hs]
  dsimp only [h] at h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ p s*(1+odds s))]

theorem capB_limit {m : ℕ → ℝ} {M : ℝ} (s : ℕ) (h : Converges m M) :
    Converges (fun n => capB s (m n)) (capB s M) :=
  (((h.const_mul ((1-p s^2)^2)).add_const ((1-p s)*p s^2*odds s)).sub_const
    (chi₀ (p s))).const_mul (x s)

theorem Chain.cap_upper_limit (b : Chain s) (hs : 3 ≤ s) :
    Converges (fun n => capRight s (b.peakAt n) ((b.T n).linearEnergy s (b.V n))
      (prob (s+1) (b.V n) (b.T n).middleRow) (prob (s+1) (b.V n) (b.T n).zero)
      ((b.T n).meanJ s (b.V n)))
      (capRight s b.m b.v b.a (baseMass s*b.ell) (p s*rho s*b.ell)) := by
  let g := p s
  let C := odds s
  let h := (5:ℝ)/4
  have hb := capB_limit s (b.peak_limit hs).1
  have hμ := b.mean_limit hs
  have hr := (((hb.mul_const h).const_add ((1+g)*h^2)).add ((hb.pow 2).div_const 4))
  have h₁ := (b.levels.2.const_mul (1+C)).mul hr
  have h₂ := (hμ.const_mul (2*h*(1/g-g))).mul b.middle_limit
  have h₃ := ((hμ.const_mul (1/g-g)).const_add (2*(1+g)*h-1-g*C-chi₀ g)).mul (b.v_limit hs)
  exact ((h₁.sub h₂).add (b.middle_limit.mul_const (capPi g))).sub h₃

namespace Chain.Peak
variable (k : Peak b)

theorem cap_lower_limit (hs : 3 ≤ s) :
    Converges (fun n => capLeft s (b.peakAt n) ((b.T n).eta (s+1) (b.V n) (k.idx n))
      (prob (s+1) (b.V n) (b.T n).zero) ((b.T n).meanJ s (b.V n))
      ((b.T n).secondMoment s (b.V n)) ((b.T n).linearEnergy s (b.V n)))
      (capLeft s b.m k.η (baseMass s*b.ell) (p s*rho s*b.ell) (secondParam s*b.ell) b.v) := by
  let g := p s
  have hm := (b.peak_limit hs).1
  have hh := ((capB_limit s hm).div_const 2).const_add (5/4)
  have h₁ := (hm.sub_const (1/4)).mul (b.levels.2.sub (k.low.const_mul g))
  have h₂ := (((hh.sub (hm.const_mul (1+g))).add ((b.mean_limit hs).div_const g)).sub_const
    (3/10)).sub (((k.low.const_mul (1+g)).const_sub 1).const_mul (3/10*g))
  exact ((h₁.add ((k.low.const_mul (6/5)).mul h₂)).sub
    ((b.second_limit.sub (b.v_limit hs)).const_mul g)).const_mul (g*(1+odds s))

theorem square_limit (hs : 3 ≤ s) (hu : Upper s) (hm : 1/4 ≤ b.m) :
    capLeft s b.m k.η (baseMass s*b.ell) (p s*rho s*b.ell) (secondParam s*b.ell) b.v ≤
      capRight s b.m b.v b.a (baseMass s*b.ell) (p s*rho s*b.ell) := by
  have hμ := ((((b.peak_limit hs).1.const_mul ((1-p s^2)^2)).add_const
    ((1-p s)*p s^2*odds s)).sub_const (chi₀ (p s))).eventually_const_lt (cap_mu_pos hs hm)
  apply le_of_tendsto_of_tendsto (k.cap_lower_limit hs) (b.cap_upper_limit hs)
  filter_upwards [hμ,k.marked] with n hh hi
  refine le_trans ?_ (b.cap_finite hs hu n hh.le)
  rw [hi.2.2]
  exact Table.cap_lower hs hu (b.standard n) hi.1 hi.2.1

end Chain.Peak
end
end FixT
