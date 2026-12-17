module

public import FixT.TruncBridge

/-! Variance and one-coordinate deficit on the four small-parameter strips. -/

@[expose] public section

namespace FixT.Trunc
noncomputable section

def unit (s : ℕ) := 1-9/10*(p s*rho s)
def mu (s : ℕ) := 1 + 2*p s - p s*odds s + (1-p s^2)*rho s
def y₀ (s : ℕ) := (1+p s)*(1-p s*rho s)/(mu s*unit s^2)
def envelope (s : ℕ) (a n : ℝ) := (coeff₀ s + coeff₁ s*a)*n
def firstRhs (s : ℕ) (a : ℝ) :=
  let g := p s
  (1+g)*(1-g*rho s)*(1-a) +
    a*(g*(1+g)/4+shiftPenalty g (odds s) 1-2*(1-g^2)*rho s*(1-a))
def firstCoef (s : ℕ) (a : ℝ) :=
  mu s - a*(1-p s^2)*rho s - coeff₀ s - coeff₁ s*a

/-- The unnormalised first-variance inequality and the normalized mixed bound. -/
structure Initial (s : ℕ) (a y n L : ℝ) : Prop where
  middle : 0 ≤ a
  small : a ≤ 1/10
  neg : 0 ≤ n
  order : n ≤ y
  mixed : L ≤ envelope s a n
  first : (mu s-a*(1-p s^2)*rho s)*(unit s^2*y) ≤ firstRhs s a + unit s^2*L

def roughGap (s : ℕ) (a : ℝ) :=
  (unit s^2*108/100)*firstCoef s a - firstRhs s a

def roofGap (s : ℕ) :=
  let g := p s
  (1+g)*(1-g*rho s) + (9/5-108/100*unit s^2)*(1-g^2)*rho s -
    g*(1+g)/4-shiftPenalty g (odds s) 1 - 996/1000*mu s*unit s^2

def basics (s : ℕ) : Prop :=
  0 < unit s ∧ 0 < mu s ∧ 0 < (1-p s^2)*rho s ∧
  0 < coeff₀ s ∧ 0 < coeff₁ s ∧ 0 < firstCoef s (1/10) ∧
  0 < roughGap s 0 ∧ 0 < roughGap s (1/10) ∧ 0 < roofGap s ∧
  coeff₁ s*smallN s < 996/1000*mu s ∧ y₀ s + coeff₀ s * smallN s / mu s < 1021/1000 ∧
  0 < smallκ s ∧ 0 < smallN s ∧ 0 < smallζ s ∧
  0 < smallξ s ∧ smallξ s < ridge (p s) ∧ p s*odds (s+1) ≤ 1 ∧ odds s ≤ odds (s+1)

def smallDeficit (s : ℕ) (m v : ℝ) :=
  let h := 35/100+p s/2
  let z := 1-h
  deficitLower (1/6) h z (p s) (baseMass s) (x (s+1)) v m -
    degreeCost (1/6) h z v * ((1-x s)*smallκ s*v/unit s)

def deficitChecks (s : ℕ) : Prop :=
  let v := unit s^2*smallN s
  0 ≤ smallDeficit s 0 0 ∧ 0 ≤ smallDeficit s (1/4) 0 ∧
    0 < smallDeficit s 0 v ∧ 0 < smallDeficit s (1/4) v

def smallRate (s : ℕ) : Prop :=
  let g := p s
  let Δ := g^2*(1+g)/(16*(1-smallξ s))
  RateCriteria (ridge g) (Δ/(1-x s)) Δ (p (s+1)) (smallξ s) (smallζ s)

variable {s : ℕ} {a y n L : ℝ}

set_option maxHeartbeats 6000000 in
theorem small_basics (hs : 3 ≤ s) (hu : s ≤ 6) :
    basics s ∧ deficitChecks s ∧ smallRate s := by
  rcases (show s=3 ∨ s=4 ∨ s=5 ∨ s=6 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [basics,deficitChecks,smallDeficit,smallRate,ridge,roughGap,roofGap,
      firstCoef,firstRhs,mu,y₀,unit,coeff₀,coeff₁,smallN,smallκ,smallζ,smallξ,chiMax,
      shiftPenalty,degreeCost,tangentCost,deficitLower,fourthFactor,rho,baseMass,odds,x,q,p,max_def]
  all_goals constructor <;> norm_num

theorem Initial.rough (h : Initial s a y n L) (hb : basics s) : y < 108/100 := by
  obtain ⟨hU,_,hρ,h₀,h₁,hd,hg₀,hg₁,_⟩ := hb
  have hp : 0 < firstCoef s a := by
    unfold firstCoef at hd ⊢
    linarith only [hd,mul_le_mul_of_nonneg_right h.small hρ.le,
      mul_le_mul_of_nonneg_left h.small h₁.le]
  have hgap : 0 < roughGap s a := by
    have he : roughGap s a = (1-10*a)*roughGap s 0 + 10*a*roughGap s (1/10) +
        2*((1-p s^2)*rho s)*a*(1/10-a) := by
      unfold roughGap firstCoef firstRhs
      ring
    rw [he]
    have hn := h.middle
    have hu := sub_nonneg.mpr h.small
    have ht : 0 ≤ 1-10*a := by linarith
    have hl : 0 < (1-10*a)*roughGap s 0 + 10*a*roughGap s (1/10) := by
      rcases hn.eq_or_lt with hz|hz
      · rw [← hz]; simpa
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    exact add_pos_of_pos_of_nonneg hl (by positivity)
  have hL : L ≤ (coeff₀ s + coeff₁ s*a)*y := h.mixed.trans
    (mul_le_mul_of_nonneg_left h.order (add_nonneg h₀.le (mul_nonneg h₁.le h.middle)))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ unit s^2 * firstCoef s a by positivity)
  unfold roughGap firstCoef at hgap
  unfold firstCoef
  linarith only [hgap,h.first,mul_le_mul_of_nonneg_left hL (sq_nonneg (unit s))]

theorem Initial.roof (h : Initial s a y n L) (hb : basics s) :
    y + 996/1000*a ≤ y₀ s + L/mu s := by
  obtain ⟨hU,hμ,hρ,_,_,_,_,_,hgap,_⟩ := id hb
  have hv := mul_le_mul_of_nonneg_left (h.rough hb).le (sq_nonneg (unit s))
  have hq : 9/5 - 108/100*unit s^2 ≤ 2*(1-a)-unit s^2*y := by
    linarith only [hv,h.small]
  have hh := h.first
  unfold firstRhs at hh
  unfold roofGap at hgap
  unfold y₀
  rw [show L/mu s = (unit s^2*L)/(mu s*unit s^2) by field_simp,
    ← add_div,le_div_iff₀ (by positivity)]
  linarith only [hh,mul_nonneg h.middle hgap.le,
    mul_le_mul_of_nonneg_left hq (mul_nonneg h.middle hρ.le)]

theorem Initial.fine (h : Initial s a y n L) (hb : basics s)
    (hn : n ≤ smallN s) : y < 1021/1000 := by
  have hr := h.roof hb
  obtain ⟨_,hm,_,h₀,h₁,_,_,_,_,hk,hy,_⟩ := hb
  have hL := h.mixed.trans (mul_le_mul_of_nonneg_left hn
    (add_nonneg h₀.le (mul_nonneg h₁.le h.middle)))
  have hsub : L/mu s ≤ coeff₀ s * smallN s / mu s + 996/1000*a := by
    rw [div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
    linarith only [hL,mul_le_mul_of_nonneg_left hk.le h.middle]
  linarith only [hr,hy,hsub]

end
end FixT.Trunc
