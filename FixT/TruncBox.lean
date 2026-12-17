module

public import FixT.TruncWeighted

/-! A common endpoint argument for all weighted estimates. -/

@[expose] public section
namespace FixT.Trunc
noncomputable section

/-- A quadratic with separate convexity in a and joint convexity in (v,n). -/
structure Box where
  const : ℝ
  linear : ℝ
  E : ℝ
  V : ℝ
  N : ℝ
  AV : ℝ
  AN : ℝ
  D : ℝ
  T : ℝ

theorem endpoints {f : ℝ → ℝ} {x l r : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (hc : (r-l)*f x ≤ (r-x)*f l+(x-l)*f r) : f x ≤ max (f l) (f r) := by
  rcases (hl.trans hr).eq_or_lt with he | he
  · have := le_antisymm hl (hr.trans he.ge)
    rw [← this]
    exact le_max_left ..
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [hc,mul_le_mul_of_nonneg_left (le_max_left (f l) (f r)) (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left (le_max_right (f l) (f r)) (sub_nonneg.mpr hl)]

theorem box_strict {f : ℝ → ℝ} {x l r a b c z : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (hc : 0 ≤ c) (he : ∀ y, f y = a + b*y + c*y^2)
    (h₁ : f l < z) (h₂ : f r < z) : f x < z := by
  refine (endpoints hl hr ?_).trans_lt (max_lt h₁ h₂)
  rw [he,he,he]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hl)) (sub_nonneg.mpr hr))
    (sub_nonneg.mpr (hl.trans hr))]

namespace Box
variable (B : Box) {a v n l r N z : ℝ}

def val (a v n : ℝ) :=
  B.const + a*B.linear + a^2*B.E + v*B.V + n*B.N +
    a*v*B.AV + a*n*B.AN + B.D*(v+B.T*n)^2

def corners (a l r N z : ℝ) : Prop :=
  B.val a l N < z ∧ B.val a l l < z ∧ B.val a r N < z ∧ B.val a r r < z

theorem along (hD : 0 ≤ B.D) (hl : l ≤ v) (hr : v ≤ r)
    (a s₀ s₁ t₀ t₁ : ℝ)
    (h₀ : B.val a (s₀+s₁*l) (t₀+t₁*l) < z) (h₁ : B.val a (s₀+s₁*r) (t₀+t₁*r) < z) :
    B.val a (s₀+s₁*v) (t₀+t₁*v) < z := by
  refine (endpoints (f := fun x => B.val a (s₀+s₁*x) (t₀+t₁*x)) hl hr ?_).trans_lt
    (max_lt h₀ h₁)
  have hh : 0 ≤ B.D * (s₁+B.T*t₁)^2 * (r-l)*(v-l)*(r-v) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD (sq_nonneg _))
      (sub_nonneg.mpr (hl.trans hr))) (sub_nonneg.mpr hl)) (sub_nonneg.mpr hr)
  unfold val
  linarith only [hh]

theorem middle (hE : 0 ≤ B.E) (hl : l ≤ a) (hr : a ≤ r)
    (h₀ : B.val l v n < z) (h₁ : B.val r v n < z) : B.val a v n < z := by
  refine (endpoints (f := fun x => B.val x v n) hl hr ?_).trans_lt (max_lt h₀ h₁)
  unfold val
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hE (sub_nonneg.mpr hl))
    (sub_nonneg.mpr hr)) (sub_nonneg.mpr (hl.trans hr))]

theorem trapezoid (hD : 0 ≤ B.D) (hl : l ≤ v) (hr : v ≤ r) (hn : N ≤ n) (hv : n ≤ v)
    (hc : B.corners a l r N z) : B.val a v n < z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have hh := B.along hD hl hr a 0 1 N 0 (z := z) (by simpa using h₁) (by simpa using h₃)
  have hd := B.along hD hl hr a 0 1 0 1 (z := z) (by simpa using h₂) (by simpa using h₄)
  simpa using B.along hD hn hv a v 0 0 1 (z := z) (by simpa using hh) (by simpa using hd)

theorem exclude (hE : 0 ≤ B.E) (hD : 0 ≤ B.D) (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hl : l ≤ v) (hr : v ≤ r) (hn : N ≤ n) (hv : n ≤ v)
    (hc : B.corners 0 l r N 0) (hc' : B.corners (1/10) l r N 0)
    (h : 0 ≤ B.val a v n) : False :=
  h.not_gt (B.middle hE ha ha' (B.trapezoid hD hl hr hn hv hc) (B.trapezoid hD hl hr hn hv hc'))

end Box

namespace Weighted
variable (W : Weighted)

def box (p₀ p₁ n₀ n₁ M₀ : ℝ) : Box :=
  let R := W.r^2-1
  let c := W.b*W.α^2+(1-W.b)*W.K+W.g^3*W.V-(2*W.α+W.g*(1-W.g)*W.C)*W.ρ
  let L := 2*W.β-W.lam*W.C+W.H
  let H := W.β^2 + 2*W.γ*(W.α + W.g*W.C - W.ρ₀)
  let K := 2*W.γ*W.ρ₀
  ⟨c+W.E, M₀-c-2*W.E, W.E, 1+W.g*(1-W.g)-W.g^3+L+H+p₀,
    L*(W.r-1)+H*R+n₀-p₀, K+p₁, K*R+n₁-p₁, 3*W.γ^2, R⟩

theorem box_val (p₀ p₁ n₀ n₁ M₀ a v n : ℝ) :
    (W.box p₀ p₁ n₀ n₁ M₀).val a v n =
      W.value a v n (p₀+p₁*a) (n₀+n₁*a) M₀ := by
  unfold box Box.val value
  dsimp only
  ring

theorem box_lower {p₀ p₁ n₀ n₁ M₀ a v n pp pn : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (hn : 0 ≤ n) (hv : n ≤ v)
    (hp : pp ≤ p₀+p₁*a) (hm : pn ≤ n₀+n₁*a) (hM : W.M ≤ M₀)
    (he : 0 ≤ W.expectation a (v/(1-a)) (n/(1-a)) pp pn) :
    0 ≤ (W.box p₀ p₁ n₀ n₁ M₀).val a v n := by
  rw [box_val]
  exact (W.of_expectation ha' he).trans (W.value_mono ha hn hv hp hm hM)

end Weighted
end
end FixT.Trunc
