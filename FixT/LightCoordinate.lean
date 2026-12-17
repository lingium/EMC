module

public import FixT.LightNegative

/-! Coordinate rates for the unweighted linear form. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {s i : ℕ} {V : Edge} {T : Table} {θ : ℝ}

def Table.w (T : Table) (s : ℕ) (V : Edge) := Cube.slope (p (s+1)) V (T.J s)
def Table.gamma (T : Table) (s : ℕ) (V : Edge) (θ : ℝ) (i : ℕ) :=
  T.rate s V θ i / T.w s V i
def Table.proportion (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  T.beta (s+1) V i / T.downSize s V i

theorem Table.Down.w_eq (ht : 3 ≤ s) (hd : T.Down V i) : T.w s V i = -T.downSize s V i :=
  hd.weight (by omega) _

theorem Table.fractions (hs : 3 ≤ s) (T : Table) (V : Edge) (i : ℕ) :
    T.proportion s V i ∈ Set.Icc (0:ℝ) 1 := by
  have hm := (T.downSize_bounds hs V i).1
  obtain ⟨hb,he⟩ := T.section_probs hs V i
  rcases hm.eq_or_lt with h | h
  · simp [proportion,← h]
  exact ⟨div_nonneg hb.1 h.le,(div_le_one h).mpr
    (le_add_of_nonneg_right (mul_nonneg (odds_pos hs).le he.1))⟩

theorem Table.Down.gamma (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hm : 0 < T.downSize s V i) :
    -(1-p s^2)*Light.gain s (T.downSize s V i) (T.proportion s V i) ≤ T.gamma s V θ i := by
  let m := T.downSize s V i
  let r := T.proportion s V i
  let g := p s
  let z := p (s+1)
  let C := odds s
  let β := T.beta (s+1) V i
  let η := T.eta (s+1) V i
  let q₀ := q (s+1)
  let B := pair z (V.erase i) (T.dies i) (disjointAvg g (V.erase i) (T.loss C i))
  have h := hd.rate_upper hs hu ht hi hθ hθ'
  change T.rate s V θ i ≤ (1-g)*q₀*(C*B) at h
  have h₁ := Table.jump_bound hs ht.extend hi
  change q₀^2*C*B ≤ (1-g^2)*C*η*m+z*g*C^2*η+g/4*β*(1-(1+g)*β) at h₁
  have hr : r*m = β := div_mul_cancel₀ _ hm.ne'
  have hh : (1-r)*m = C*η := by rw [sub_mul,one_mul,hr]; unfold m downSize β η C; ring
  have he : (1-g^2)*C*η*m+z*g*C^2*η+g/4*β*(1-(1+g)*β) = Light.gain s m r * m := by
    change _ = ((1-r)*((1-g^2)*m+z*g*C)+g*r*(1-(1+g)*r*m)/4)*m
    rw [← hr]
    linear_combination -((1-g^2)*m+z*g*C)*hh
  have h₂ : (1-g)*q₀*(C*B) = (1-g^2)*(q₀^2*C*B) := by
    have ht' : (1+g)*q₀ = 1 := bias_inverse hs
    linear_combination -(1-g)*q₀*C*B*ht'
  have h₃ := (conditional_bias hs).2.2.2
  have hpos : 0 ≤ 1-g^2 := sub_nonneg.mpr (pow_le_one₀ h₃.1.le h₃.2)
  rw [Table.gamma, hd.w_eq hs,div_neg,le_neg,div_le_iff₀ hm]
  rw [he] at h₁
  rw [h₂] at h
  change _ ≤ -(-(1-g^2)*Light.gain s m r)*m
  linarith only [h,mul_le_mul_of_nonneg_left h₁ hpos]

namespace Light

def point (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  (input s).basic (T.w s V i)-(input s).lam*T.gamma s V (4/5) i

theorem up_bound (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Up V i) (hw : 0 < T.w s V i) (hj : 0 ≤ T.meanJ s V) :
    let W := input s
    point T s V i ≤ W.kP+W.L*(1-T.meanJ s V) -
      W.ξ*W.cut*min (prob (s+1) V T.middleRow) (1/10) := by
  let g := p s
  have hg : 0 < g := (probs hs).1
  have hg' : g ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hc := light_rate_criteria hs
  have hb : rateFactor s (4/5) = 1+(1-p s)*odds s/5 := by unfold rateFactor;ring
  have h₁ := hd.rate_floor hs hu ht hi (θ := 4/5) (ξ := 1-2*g/3) (ζ := 7/50+g/2)
    (Δ := 3*g*(1+g)/32) (by norm_num) (by norm_num) (by linarith) (by linarith) (by positivity)
    (by positivity) (by unfold g; exact le_of_eq (by ring))
    (by rw [hb,show (7:ℝ)/50=14/100 by norm_num];exact hc) hw hj (min_le_left _ (1/10)) (min_le_right ..)
  have hh : T.w s V i ≤ 1-T.meanJ s V :=
    sub_nonneg.mp ((Table.midOne_bounds hs ht hi).1.trans (Table.midOne_bounds hs ht hi).2)
  exact positive_bound hs hw.le hh (sub_le_self _ hj) h₁

end Light
end
end FixT
