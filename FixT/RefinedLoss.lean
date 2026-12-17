module

public import FixT.JointLimit

/-! Keep the two jump coefficients separate when a large downward weight exists. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

def chi₀ (g : ℝ) := g*(1-g^2)/4
def capMu (g C m : ℝ) := (1-g^2)^2*m + (1-g)*g^2*C - chi₀ g

private theorem jump_refinement {g z C β η m M : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hz : (1+g)*z = g)
    (hc : 0 ≤ C) (he : 0 ≤ η)
    (hm : m = β+C*η) (hu : m ≤ M) :
    (1-g^2)*((1-g^2)*C*η*m+z*g*C^2*η+g/4*β*(1-(1+g)*β)) ≤
      chi₀ g*m+C*capMu g C M*η := by
  have h₁ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1-g^2)^2*C*η)
  have h₂ := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hg hg' (n := 2)))
    (show 0 ≤ g*(1+g)*β^2 by positivity)
  unfold capMu chi₀
  linarith only [h₁,h₂,congrArg (fun a => (1-g)*g*C^2*η*a) hz,congrArg (fun a => g*(1-g^2)*a) hm]

variable {V : Edge} {T : Table} {s i : ℕ}

def Table.d (T : Table) (X : Edge) := flag (T.zero X)

theorem Table.Down.d_slope {t : ℕ} (ht : 3 ≤ t) (hd : T.Down V i) :
    Cube.slope (p t) V T.d i = T.eta t V i := by
  unfold Cube.slope eta
  rw [show 1-p t = q t by linarith [(probs ht).2.2]]
  apply congrArg (q t * ·)
  refine bern_congr fun A ha => ?_
  have h := (hd _ (ha.trans (erase_subset ..))).1
  by_cases hb : T.B (insert i A)
  · simp [diff,d,zero,dropLow,flag,hb,h hb]
  by_cases h' : T.B A <;> simp [diff,d,zero,dropLow,flag,hb,h']

theorem Table.Up.d_slope {t : ℕ} (ht : 3 ≤ t) (hd : T.Up V i) :
    Cube.slope (p t) V T.d i ≤ 0 := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  unfold Cube.slope
  apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
  refine (bern_le hp.le (by linarith) ?_).trans_eq (bern_const (p t) (V.erase i) 0)
  intro A ha
  exact sub_nonpos.mpr (flag_mono (mt (hd _ (ha.trans (erase_subset ..))).1))

theorem Table.refined_at (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) {M : ℝ} (hM : T.peak s V ≤ M) (hm : 0 ≤ capMu (p s) (odds s) M) :
    let z := p (s+1)
    let g := p s
    let C := odds s
    let w := Cube.slope z V (T.J s) i
    let r := Cube.slope z V T.d i
    C*capMu g C M*(w*r)-chi₀ g*w^2 ≤ (1-g^2)*((q (s+1))^2*T.directional s V i)*w := by
  obtain ⟨hz,hz',_,hg,hg'⟩ := conditional_bias hs
  have hc := odds_pos hs
  have hd : 0 ≤ 1-p s^2 := sub_nonneg.mpr (pow_le_one₀ hg.le hg')
  have hχ : 0 ≤ chi₀ (p s) := by unfold chi₀; positivity
  dsimp only
  rcases ht.unate i hi with h | h
  · obtain ⟨hw,hdir⟩ := h.signed hs hu ht hi
    have hr := h.d_slope (by omega : 3 ≤ s+1)
    exact (sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hc.le hm) (mul_nonpos_of_nonneg_of_nonpos hw hr))
      (mul_nonneg hχ (sq_nonneg _)))).trans (by positivity)
  · have hh := h.signed hs hu ht hi
    obtain ⟨_,he⟩ := T.section_probs hs V i
    let m := T.downSize s V i
    have hmu : m ≤ M := (peak_max hi h s).trans hM
    have hmp : 0 ≤ m := (T.downSize_bounds hs V i).1
    have h₁ := mul_le_mul_of_nonneg_left (jump_bound hs ht.extend hi) hd
    have h₂ := jump_refinement hg.le hg' (p_mul hs) hc.le he.1
      (show m = T.beta (s+1) V i + odds s*T.eta (s+1) V i from rfl) hmu
    have h₃ : (1-p s^2)*(q (s+1)^2*T.directional s V i) ≤
        chi₀ (p s)*m+odds s*capMu (p s) (odds s) M*T.eta (s+1) V i := by
      have hhh := h₁.trans h₂
      linarith only [hhh,mul_le_mul_of_nonneg_left hh (mul_nonneg hd (sq_nonneg (q (s+1))))]
    have hw : Cube.slope (p (s+1)) V (T.J s) i = -m := h.weight (by omega) _
    rw [hw,h.d_slope (by omega)]
    linarith only [mul_le_mul_of_nonneg_right h₃ hmp]

def Table.zeroLinear (T : Table) (s : ℕ) (V : Edge) :=
  pair (p (s+1)) V (first (p (s+1)) V (T.J s)) T.d

theorem Table.refined_mixed (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    {M : ℝ} (hM : T.peak s V ≤ M) (hm : 0 ≤ capMu (p s) (odds s) M) :
    odds s*capMu (p s) (odds s) M*T.zeroLinear s V - chi₀ (p s)*T.linearEnergy s V ≤
      T.mixed s V := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  have hsum := sum_le_sum (s := V) fun i hi => refined_at hs hu ht hi hM hm
  simp only [sum_sub_distrib,← mul_sum] at hsum
  let w := Cube.slope (p (s+1)) V (T.J s)
  have hgrad := gradient_formula hz hz' he hg V w (T.J s)
  change pair _ _ _ (fun A => T.J s A*T.Z s V A) =
    (1-p s)*p (s+1)*∑ i ∈ V, w i*T.directional s V i at hgrad
  have heq : (1-p s)*p (s+1) = p s*((1-p s^2)*q (s+1)^2) := by
    rw [show q (s+1) = 1-p (s+1) by linarith [(probs (show 3 ≤ s+1 by omega)).2.2]]
    linear_combination (-(1-p s)*(1 + p s*(1-p (s+1)))) * he
  rw [mixed,zeroLinear,linearEnergy,first_eq_lin hz hz' he,energy_sum hz hz' he,
    hgrad,lin_pair hz hz' he,heq]
  rw [show p s*((1-p s^2)*q (s+1)^2)*(∑ i ∈ V, w i*T.directional s V i) =
      p s * ∑ i ∈ V, (1-p s^2)*(q (s+1)^2*T.directional s V i)*w i by
        rw [mul_assoc,mul_sum]
        exact congrArg (p s * ·) (sum_congr rfl fun _ _ => by ring)]
  unfold w
  linarith only [mul_le_mul_of_nonneg_left hsum hg.le]

theorem Table.translate (s : ℕ) (T : Table) (V : Edge) (h B : ℝ) :
    T.translated s V (h+B/2) =
      T.translated s V h + (1+odds s)*B*T.zeroLinear s V +
        (1+odds s)*(B*h+B^2/4)*prob (s+1) V T.zero := by
  rw [translated,translated,zeroLinear,pair,prob,← bern_mul,← bern_mul,← bern_add,← bern_add]
  apply bern_congr
  intro A _
  unfold zeroTerm d
  ring

end
end FixT
