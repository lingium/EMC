module

public import LargeKT.CanonicalLaw

/-!
# Bernoulli approximants to compensated Poisson sums

The trial value is the negative of the compensated sum. Its jumps are downward.
All comparisons hold for arbitrary shifts of the test functions, so a new independent
Bernoulli trial can be added without any regularity assumption at the threshold.
-/

@[expose] public section

open Finset MeasureTheory Real

namespace LargeKT.Canonical

noncomputable section

structure Trial where
  ι : Type
  finite : Fintype ι
  p : ι → ℝ
  x : ι → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

attribute [instance] Trial.finite

namespace Trial

def zero : Trial where
  ι := Unit
  finite := inferInstance
  p := fun _ => 1
  x := fun _ => 0
  nonneg := fun _ => zero_le_one
  total := by simp

def mean (W : Trial) (f : ℝ → ℝ) := ∑ i, W.p i * f (W.x i)

theorem mono (W : Trial) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    W.mean f ≤ W.mean g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (W.nonneg _)

theorem mean_nonneg (W : Trial) {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ W.mean f :=
  sum_nonneg fun _ _ => mul_nonneg (W.nonneg _) (h _)

theorem mean_const (W : Trial) (c : ℝ) : W.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, W.total, one_mul]

theorem mean_add (W : Trial) (f g : ℝ → ℝ) :
    W.mean (fun x => f x + g x) = W.mean f + W.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (W : Trial) (f g : ℝ → ℝ) :
    W.mean (fun x => f x - g x) = W.mean f - W.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_mul (W : Trial) (a : ℝ) (f : ℝ → ℝ) :
    W.mean (fun x => a * f x) = a * W.mean f := by
  rw [mean, mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

def add (W : Trial) (u p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Trial where
  ι := W.ι ⊕ W.ι
  finite := inferInstance
  p := Sum.elim (fun i => (1-p)*W.p i) (fun i => p*W.p i)
  x := Sum.elim (fun i => W.x i+p*u) (fun i => W.x i+p*u-u)
  nonneg := by
    rintro (i | i)
    · exact mul_nonneg (sub_nonneg.mpr hp') (W.nonneg i)
    · exact mul_nonneg hp (W.nonneg i)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, W.total, mul_one, sub_add_cancel]

theorem mean_step (W : Trial) {u p : ℝ} {hp : 0 ≤ p} {hp' : p ≤ 1} (f : ℝ → ℝ) :
    (W.add u p hp hp').mean f = (1-p)*W.mean (fun x => f (x+p*u)) +
      p*W.mean (fun x => f (x+p*u-u)) := by
  change (∑ i : W.ι ⊕ W.ι, (W.add u p hp hp').p i * f ((W.add u p hp hp').x i)) = _
  rw [Fintype.sum_sum_type]
  simp only [mean, add, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← mul_sum]

def Palm (W : Trial) (g H : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ a, W.mean (fun x => x * g (x+a)) ≤ v * W.mean (fun x => H (x+a))

theorem Palm.step {W : Trial} {g H : ℝ → ℝ} {v u p c : ℝ} (h : W.Palm g H v)
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ c) (hH : ∀ x, 0 ≤ H x)
    (hstep : ∀ x, g x - g (x-u) ≤ c * H x) :
    (W.add u p hp hp').Palm g H (v + u*p*c) := by
  intro a
  let t := p*u+a
  let G := fun x => g (x+t)
  let G' := fun x => g (x+(t-u))
  let H₀ := fun x => H (x+t)
  let H₁ := fun x => H (x+(t-u))
  have hdiff : W.mean G - W.mean G' ≤ c * W.mean H₀ := by
    rw [← mean_sub, ← mean_mul]
    apply mono
    intro x
    unfold G G' H₀
    rw [← add_sub_assoc]
    exact hstep _
  have hzero := W.mean_nonneg (f := H₁) (fun _ => hH _)
  have h1 := mul_le_mul_of_nonneg_left (h t) (sub_nonneg.mpr hp')
  have h2 := mul_le_mul_of_nonneg_left (h (t-u)) hp
  have h3 := mul_le_mul_of_nonneg_left hdiff (mul_nonneg (mul_nonneg hu hp) (sub_nonneg.mpr hp'))
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu hp) hp) hc) hzero
  rw [mean_step, mean_step]
  simp only [show ∀ x, x+p*u-u+a = x+(t-u) from fun x => by unfold t; ring,
    show ∀ x, x+p*u+a = x+t from fun x => by unfold t; ring, sub_mul, add_mul,
    mean_sub, mean_add, mean_mul]
  unfold G G' H₀ H₁ at *
  linarith only [h1,h2,h3,h4]

def hit (q x : ℝ) : ℝ := if q < x then 1 else 0

def stop (q x : ℝ) := (x-q) * hit q x

def tilted (q s x : ℝ) := Real.exp (s*x) * hit q x

def excess (q s x : ℝ) := tilted q s x - Real.exp (s*q) * hit q x

theorem stop_step {u : ℝ} (hu : 0 ≤ u) (q x : ℝ) :
    stop q x - stop q (x-u) ≤ u * hit q x := by
  unfold stop hit
  split_ifs <;> simp <;> linarith

theorem excess_step {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (q x : ℝ) :
    excess q s x - excess q s (x-u) ≤ (1 - Real.exp (-s*u)) * tilted q s x := by
  have he : Real.exp (-s*u) * Real.exp (s*x) = Real.exp (s*(x-u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold excess tilted hit
  split_ifs with h h'
  · simp only [mul_one]
    linarith
  · simp only [mul_one, mul_zero]
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (not_lt.mp h') hs)]
  · linarith
  · simp



/-- Exponential cost of replacing one Bernoulli variable by a Poisson one. -/
theorem exp_error {p z : ℝ} (hp : p ≤ 1/2) (hz : 0 ≤ z) (hzp : z ≤ p) :
    Real.exp (-z-2*p^2) ≤ 1-z := by
  have h1 : 0 < 1-z := by linarith
  rw [← Real.le_log_iff_exp_le h1]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ h1]
  nlinarith [mul_le_mul_of_nonneg_right hzp hz,
    mul_le_mul_of_nonneg_right hzp (show 0 ≤ p by linarith),
    mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-z by linarith) (sq_nonneg p)]

def Good (W : Trial) (V D δ : ℝ) : Prop :=
  ∃ (K k : ℝ → ℝ), K 0 = 0 ∧ (∀ s, 0 ≤ s → HasDerivAt K (k s) s) ∧
    (∀ s, 0 ≤ s → V * unitExponent s + D * unitDeficit s ≤ K s) ∧
    (∀ s, 0 ≤ s → Real.exp (K s - δ) ≤ W.mean (fun x => Real.exp (s*x))) ∧
    (∀ q, W.Palm (stop q) (hit q) V) ∧
    (∀ q s, 0 ≤ s → W.Palm (excess q s) (tilted q s) (k s))

theorem good_zero : Good zero 0 0 0 := by
  refine ⟨fun _ => 0, fun _ => 0, rfl, fun _ _ => hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp
  · intro s _
    change Real.exp (0-0) ≤ ∑ i : Unit, (1 : ℝ) * Real.exp (s * 0)
    simp
  · intro q a
    change (∑ _ : Unit, (1:ℝ) * (0 * stop q (0 + a))) ≤ 0 * _
    simp
  · intro q s _ a
    change (∑ _ : Unit, (1:ℝ) * (0 * excess q s (0 + a))) ≤ 0 * _
    simp

private theorem mean_exp_shift (W : Trial) (a s : ℝ) :
    W.mean (fun x => Real.exp (s*(x+a))) = Real.exp (s*a) * W.mean (fun x => Real.exp (s*x)) := by
  rw [← mean_mul]
  simp only [mul_add, Real.exp_add]
  exact congrArg (mean W) (funext (fun _ => mul_comm ..))

theorem Good.step {W : Trial} {V D δ u p : ℝ} (h : W.Good V D δ)
    (hu : 0 < u) (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    (W.add u p hp (by linarith)).Good (V+p*u^2) (D+p*u^2*(1-u)) (δ+2*p^2) := by
  obtain ⟨K,k,h0,hk,hlo,hmgf,hstop,hexp⟩ := h
  let J := fun s => p * (Real.exp (-s*u) - 1 + s*u)
  let j := fun s => u*p*(1-Real.exp (-s*u))
  refine ⟨fun s => K s + J s, fun s => k s + j s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [J,h0]
  · intro s hs
    have hid := hasDerivAt_id' s
    have hJ : HasDerivAt J (j s) s := by
      unfold J j
      convert ((((hid.neg.mul_const u).exp.sub_const 1).add (hid.mul_const u)).const_mul p) using 1
      ring!
    exact (hk s hs).add hJ
  · intro s hs
    have ht := jumpExponent_tangent u hs
    rw [jumpExponent, ite_eq_right hu.ne', le_div_iff₀ (sq_pos_of_pos hu)] at ht
    unfold J
    linarith only [hlo s hs, mul_le_mul_of_nonneg_left ht hp]
  · intro s hs
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hu.le)
    have h₁ := exp_error hp' (mul_nonneg hp (sub_nonneg.mpr he))
      (show p*(1-Real.exp (-s*u)) ≤ p from mul_le_of_le_one_right hp (by linarith [Real.exp_pos (-s*u)]))
    have heq : K s + J s - (δ+2*p^2) =
        (K s - δ) + s*(p*u) + (-(p*(1-Real.exp (-s*u)))-2*p^2) := by unfold J; ring
    rw [heq, Real.exp_add, Real.exp_add, mean_step]
    simp_rw [show ∀ x, x+p*u-u = x + (p*u-u) from fun x => by ring]
    rw [mean_exp_shift, mean_exp_shift, show s*(p*u-u) = s*(p*u) + -s*u by ring, Real.exp_add]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hmgf s hs) (Real.exp_pos (s*(p*u))).le)
      h₁ (Real.exp_pos _).le (mul_nonneg (W.mean_nonneg (fun _ => (Real.exp_pos _).le))
        (Real.exp_pos _).le)).trans_eq ?_
    ring
  · intro q
    have hh := (hstop q).step hu.le hp (by linarith : p ≤ 1) hu.le
      (fun x => by unfold hit; split <;> norm_num) (stop_step hu.le q)
    rwa [show V + p*u^2 = V + u*p*u by ring]
  · intro q s hs
    apply (hexp q s hs).step hu.le hp (by linarith)
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hu.le))
    · intro x
      unfold tilted hit
      split <;> positivity
    · exact excess_step hu.le hs q


def event (W : Trial) (V ε : ℝ) := W.mean (fun x => hit ε (x+(1-V)))

def test (W : Trial) (V ε s : ℝ) := W.mean (fun x => tilted ε s (x+(1-V)))

def testSlope (W : Trial) (V ε s : ℝ) :=
  W.mean (fun x => (x+(1-V)) * tilted ε s (x+(1-V)))

theorem test_deriv (W : Trial) (V ε s : ℝ) :
    HasDerivAt (W.test V ε) (W.testSlope V ε s) s := by
  unfold test testSlope mean
  apply HasDerivAt.fun_sum
  intro i _
  have hid := hasDerivAt_id' s
  unfold tilted
  convert (((hid.mul_const (W.x i + (1-V))).exp.mul_const
    (hit ε (W.x i+(1-V)))).const_mul (W.p i)) using 1
  ring

@[simp] theorem test_zero (W : Trial) (V ε : ℝ) : W.test V ε 0 = W.event V ε := by
  simp [test, event, tilted]

theorem event_nonneg (W : Trial) (V ε : ℝ) : 0 ≤ W.event V ε :=
  W.mean_nonneg (fun _ => by unfold hit; split <;> norm_num)

private theorem threshold_moment {W : Trial} {V ε : ℝ}
    (h : W.Palm (stop ε) (hit ε) V) (hV : 0 ≤ V) (he : 0 ≤ ε) :
    W.mean (fun x => x * hit ε (x+(1-V))) ≤ (V+ε) * W.event V ε := by
  have hh := h (1-V)
  have hi : W.mean (fun x => (1+V+ε)* (x * hit ε (x+(1-V)) -
        (V+ε) * hit ε (x+(1-V)))) ≤
      W.mean (fun x => x * stop ε (x+(1-V)) - V * hit ε (x+(1-V))) := by
    apply W.mono
    intro x
    unfold stop hit
    split
    · linarith [sq_nonneg (x - (V+ε))]
    · simp
  rw [mean_mul, mean_sub, mean_mul W (V+ε), mean_sub, mean_mul W V] at hi
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hi.trans (sub_nonpos.mpr hh)) (by positivity))

theorem test_upper {W : Trial} {V ε s z : ℝ} (h : W.Palm (stop ε) (hit ε) V)
    (hh : W.Palm (excess ε s) (tilted ε s) z) (hV : 0 ≤ V) (he : 0 ≤ ε) :
    W.testSlope V ε s - (1-V+z) * W.test V ε s ≤
      Real.exp (s*ε) * ((V+ε) * W.event V ε) := by
  have h1 := threshold_moment h hV he
  have h2 := hh (1-V)
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (s*ε)).le
  simp only [excess, mul_sub, mul_left_comm _ (Real.exp (s*ε)), mean_sub, mean_mul W (Real.exp (s*ε))]
    at h2
  unfold testSlope test
  simp only [add_mul, mean_add, mean_mul W (1-V)]
  linarith only [h2,h3]

theorem test_lower {W : Trial} {s ε V K δ : ℝ} (hs : 0 ≤ s)
    (h : Real.exp (K - δ) ≤ W.mean (fun x => Real.exp (s*x))) :
    Real.exp ((1-V)*s + K - δ) ≤ W.test V ε s + Real.exp (s*ε) := by
  have h1 : W.mean (fun x => Real.exp (s*(x+(1-V)))) ≤
      W.mean (fun x => tilted ε s (x+(1-V)) + Real.exp (s*ε)) := by
    apply W.mono
    intro x
    unfold tilted hit
    split
    · simp [(Real.exp_pos (s*ε)).le]
    · rename_i hx
      simpa using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (not_lt.mp hx) hs)
  rw [mean_exp_shift, mean_add, mean_const] at h1
  rw [show (1-V)*s + K - δ = s*(1-V)+(K-δ) by ring, Real.exp_add]
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans h1

end Trial

end

end LargeKT.Canonical

