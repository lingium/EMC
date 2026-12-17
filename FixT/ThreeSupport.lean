module

public import FixT.ThreeForms
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Nonconstant three-colour supports

The two Cauchy inequalities below remove the parts of G perpendicular to U.
Clearing the positive factor α gives polynomial identities, valid also when
the three Gram vectors are dependent. The estimate controls the full
distance of the four scalar coefficients from the appropriate kernel.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace FixT.Three
noncomputable section

def corr (d : ℕ) := (-1/2 : ℝ)^d
def alpha (r : ℝ) := (1+r)/2
def omega (r : ℝ) (d : ℕ) := (1-4*r)/(6*d) + r/2

theorem corr_high {d : ℕ} (hd : 3 ≤ d) : -1/8 ≤ corr d ∧ corr d ≤ 1/16 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [corr]
  | succ d _ ih =>
    rw [show corr (d+1) = corr d * (-1/2) by unfold corr; rw [pow_succ]]
    constructor <;> linarith [ih.1, ih.2]

theorem alpha_bounds {d : ℕ} (hd : 1 ≤ d) :
    0 < 8 * alpha (corr d) ∧ 8 * alpha (corr d) ≤ 5 := by
  by_cases hh : 3 ≤ d
  · obtain ⟨h₁,h₂⟩ := corr_high hh
    unfold alpha
    constructor <;> linarith
  rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl <;> norm_num [alpha, corr]

theorem omega_upper {d : ℕ} (hd : 2 ≤ d) :
    omega (corr d) d ≤ omega (corr d) 3 := by
  rcases hd.eq_or_lt with he | he
  · subst d
    norm_num [omega, corr]
  unfold omega
  apply add_le_add_left
  apply div_le_div_of_nonneg_left _ (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by norm_num)
  · linarith [(corr_high he).2]

/-- Terms independent of the components of G orthogonal to U. -/
def base (r b k q p : ℝ) :=
  termA b k b k + r*termB b k b k + termC b k q p +
    (-4*q+12*p)*(r*b-q) + (12*b+6*k)*(2*p-2*k-b)

def correction (r w u l h : ℝ) :=
  2*((4*u+r*l-r*h/2)^2 - alpha r * (l^2+2*r*l*h+w*h^2))

def reduced (r w b k q p : ℝ) :=
  8 * alpha r * base r b k q p +
    correction r w q (3*b+k) 0 + correction r w p (6*b) (12*b+6*k)

theorem reduced_eq_form (r b k q p : ℝ) :
    reduced r (omega r 3) b k q p = form r b k q p := by
  unfold reduced correction alpha base termA termB termC form omega
  norm_num
  ring

theorem reduced_eq_first (b k q p : ℝ) :
    reduced (corr 1) (omega (corr 1) 1) b k q p = first b k q p := by
  unfold reduced correction alpha base termA termB termC first form omega corr
  norm_num
  ring

theorem reduced_ge_form {d : ℕ} (hd : 2 ≤ d) (b k q p : ℝ) :
    form (corr d) b k q p ≤ reduced (corr d) (omega (corr d) d) b k q p := by
  have ha : 0 ≤ alpha (corr d) := by linarith [(alpha_bounds (by omega : 1 ≤ d)).1]
  have h := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr (omega_upper hd))) (sq_nonneg (12*b+6*k))
  rw [← reduced_eq_form]
  unfold reduced correction
  linarith only [h]

def penalty (d : ℕ) (b k q p : ℝ) :=
  if d = 1 then residual (1/4) b k q p
  else if d = 2 then residual 1 b k q p
  else sizeSq b k q p

theorem penalty_nonneg (d : ℕ) (b k q p : ℝ) : 0 ≤ penalty d b k q p := by
  unfold penalty residual sizeSq
  split_ifs <;> positivity

theorem reduced_gap {d : ℕ} (hd : 1 ≤ d) (b k q p : ℝ) :
    penalty d b k q p ≤ 10 * reduced (corr d) (omega (corr d) d) b k q p := by
  by_cases h₁ : d = 1
  · subst d
    rw [reduced_eq_first]
    simp only [penalty, ↓reduceIte]
    linarith only [first_gap b k q p, residual_nonneg (1/4) b k q p]
  have h := reduced_ge_form (by omega : 2 ≤ d) b k q p
  by_cases h₂ : d = 2
  · subst d
    rw [show corr 2 = 1/4 by norm_num [corr]] at h ⊢
    simp only [penalty, OfNat.ofNat_ne_one, ↓reduceIte]
    linarith only [h, second_gap b k q p]
  have hh := corr_high (by omega : 3 ≤ d)
  rw [penalty, ite_eq_right h₁, ite_eq_right h₂]
  have hsz : 0 ≤ sizeSq b k q p := by unfold sizeSq; positivity
  linarith only [h, high_gap hh.1 hh.2 b k q p, hsz]

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A U V : E} {d : ℕ}

/-- The six Gram entries used by the support estimate. -/
structure Gram (d : ℕ) (A U V : E) : Prop where
  aa : ⟪A,A⟫ = 1
  uu : ⟪U,U⟫ = alpha (corr d)
  vv : ⟪V,V⟫ = omega (corr d) d
  au : ⟪A,U⟫ = corr d
  av : ⟪A,V⟫ = corr d
  uv : ⟪U,V⟫ = -corr d/2

def support (d : ℕ) (b k : ℝ) (A U V Q P : E) :=
  let q := ⟪Q,U⟫
  let p := ⟪P,U⟫
  termA b k b k + corr d*termB b k b k + termC b k q p +
    termD b k ⟪Q,A⟫ ⟪P,A⟫ + 4*(‖Q‖^2 + ‖P‖^2) +
    (-4*q+12*p)*(corr d*b-q) + (12*b+6*k)*(2*p+2*⟪P,V⟫-2*k-b)

private theorem Gram.complete (g : Gram d A U V) (Z : E) (l h : ℝ) :
    correction (corr d) (omega (corr d) d) ⟪Z,U⟫ l h ≤
      8*alpha (corr d) * (4*‖Z‖^2 + 2*l*⟪Z,A⟫ + 2*h*⟪Z,V⟫) := by
  have hc := real_inner_mul_inner_self_le ((4:ℝ) • Z + l • A + h • V) U
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm Z A, real_inner_comm Z V, real_inner_comm A V, real_inner_comm U V,
    g.aa, g.uu, g.vv, g.au, g.av, g.uv, real_inner_self_eq_norm_sq Z] at hc
  unfold correction
  linarith only [hc]

theorem Gram.lower (g : Gram d A U V) (b k : ℝ) (Q P : E) :
    reduced (corr d) (omega (corr d) d) b k ⟪Q,U⟫ ⟪P,U⟫ ≤
      8*alpha (corr d) * support d b k A U V Q P := by
  unfold reduced base support termD
  linarith only [g.complete Q (3*b+k) 0, g.complete P (6*b) (12*b+6*k)]

theorem Gram.nonneg (g : Gram d A U V) (hd : 1 ≤ d) (b k : ℝ) (Q P : E) :
    0 ≤ support d b k A U V Q P := by
  apply nonneg_of_mul_nonneg_right _ (alpha_bounds hd).1
  linarith only [g.lower b k Q P, reduced_gap hd b k ⟪Q,U⟫ ⟪P,U⟫,
    penalty_nonneg d b k ⟪Q,U⟫ ⟪P,U⟫]

theorem Gram.gap (g : Gram d A U V) (hd : 1 ≤ d) (b k : ℝ) (Q P : E) :
    penalty d b k ⟪Q,U⟫ ⟪P,U⟫ ≤ 50 * support d b k A U V Q P := by
  have hh := mul_le_mul_of_nonneg_right (alpha_bounds hd).2 (g.nonneg hd b k Q P)
  linarith only [hh, g.lower b k Q P, reduced_gap hd b k ⟪Q,U⟫ ⟪P,U⟫]

end
end FixT.Three
