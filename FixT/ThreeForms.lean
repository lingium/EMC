module

public import FixT.Parameters

/-!
# Quadratic forms for three colours

All four interpolation forms are completed into squares over the reals.
We first subtract explicit penalties transverse to the two kernels. This
gives quantitative estimates for stability with no compactness argument.
-/

@[expose] public section

namespace FixT.Three

noncomputable section

/-- The four bilinear terms in the order of Appendix A. -/
def termA (b k b' k' : ℝ) := 38*b*b' + 37*b*k' + 27*k*k'
def termB (b k b' k' : ℝ) := 25*b*b' + 38*b*k' + 17*k*k'
def termC (b k q p : ℝ) := (-8*b+21*k)*q + (-32*b-31*k)*p
def termD (b k q p : ℝ) := (6*b+2*k)*q + 12*b*p

/-- Integrand of the upper estimate, before averaging colours. -/
def integrand (b k b' k' q p q' p' : ℝ) :=
  termA b k b k + termB b k b' k' + termC b k q p + termD b k q' p' + 4*(q^2+p^2)

def constant (b k q p : ℝ) :=
  integrand b k b k q p q p + (-4*q + 12*p)*(b-q)

theorem constant_matrix (b k q p : ℝ) :
    2*constant b k q p =
      126*b^2 + 88*k^2 + 16*q^2 + 8*p^2 +
      2*(75*b*k - 6*b*q - 8*b*p + 23*k*q - 31*k*p - 12*q*p) := by
  unfold constant integrand termA termB termC termD
  ring

def form (r b k q p : ℝ) :=
  (51-33*r-66*r^2)*b^2 + (57+115*r+78*r^2)*k^2 + (48+16*r)*q^2 + 32*p^2 +
    2*((7+27*r+26*r^2)*b*k + (-16-8*r^2)*b*q + (-16+8*r+24*r^2)*b*p +
      (42+50*r)*k*q + (-38-62*r)*k*p + (-24-24*r)*q*p)

def first (b k q p : ℝ) := form (-1/2) b k q p - 6*(2*b+k)^2

def mixed (b k q p : ℝ) :=
  2*form (1/16) b k q p - (form (-1/8) b k q p + form (1/4) b k q p)/2

def sizeSq (b k q p : ℝ) := b^2 + k^2 + q^2 + p^2

def residual (c b k q p : ℝ) :=
  (k-b)^2 + (q-c*b)^2 + (p-3*c*b)^2

theorem first_square (b k q p : ℝ) :
    first b k q p = 27*(b-(12*k+18*q+14*p)/27)^2 +
      23/3*(k+27*q/23-119*p/69)^2 + 401/23*(q-p/3)^2 := by
  unfold first form
  ring

theorem second_square (b k q p : ℝ) :
    form (1/4) b k q p = 309/8*(b+41*k/103-44*q/103-100*p/309)^2 +
      8704/103*(k+185*q/256-147*p/256)^2 + 105/128*(q-p/3)^2 := by
  unfold form
  ring

theorem first_gap (b k q p : ℝ) :
    residual (1/4) b k q p ≤ first b k q p := by
  let x := k-b
  let y := q-b/4
  let z := p-3*b/4
  have he : first b k q p - residual (1/4) b k q p =
      12*(x+17*y/12-7*z/12)^2 + 179/12*(y-25*z/179)^2 + 4766/179*z^2 := by
    unfold first form residual x y z
    ring
  rw [← sub_nonneg, he]
  positivity

theorem second_gap (b k q p : ℝ) :
    residual 1 b k q p / 10 ≤ form (1/4) b k q p := by
  let x := k-b
  let y := q-b
  let z := p-3*b
  have he : form (1/4) b k q p - residual 1 b k q p / 10 =
      3621/40*(x+2180*y/3621-2140*z/3621)^2 +
      691199/36210*(y+80000*z/691199)^2 + 179381/6911990*z^2 := by
    unfold form residual x y z
    ring
  rw [← sub_nonneg, he]
  positivity

theorem left_gap (b k q p : ℝ) :
    sizeSq b k q p ≤ form (-1/8) b k q p := by
  have he : form (-1/8) b k q p - sizeSq b k q p =
      1699/32*(b+(129*k-516*q-532*p)/1699)^2 +
      144543/3398*(k+(502555*q-394001*p)/578172)^2 +
      36837053/4625376*(q-3943735*p/36837053)^2 + 219145342/36837053*p^2 := by
    unfold form sizeSq
    ring
  rw [← sub_nonneg, he]
  positivity

theorem mixed_gap (b k q p : ℝ) :
    sizeSq b k q p / 4 ≤ mixed b k q p := by
  have he : mixed b k q p - sizeSq b k q p / 4 =
      203/4*(b+9*k/58-9*q/29-65*p/203)^2 +
      27969/464*(k+(22072*q-18260*p)/27969)^2 +
      176836/27969*(q+57397*p/707344)^2 + 16095089/19805632*p^2 := by
    unfold mixed form sizeSq
    ring
  rw [← sub_nonneg, he]
  positivity

theorem residual_nonneg (c b k q p : ℝ) : 0 ≤ residual c b k q p := by
  unfold residual
  positivity

theorem residual_zero (c b k q p : ℝ) :
    residual c b k q p = 0 ↔ k = b ∧ q = c*b ∧ p = 3*c*b := by
  unfold residual
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
      linarith only [h, sq_nonneg (k-b), sq_nonneg (q-c*b), sq_nonneg (p-3*c*b)]
  · rintro ⟨rfl,rfl,rfl⟩
    ring

theorem first_kernel (b k q p : ℝ) :
    first b k q p = 0 ↔ k = b ∧ q = b/4 ∧ p = 3*b/4 := by
  constructor
  · intro h
    have he := (residual_zero _ _ _ _ _).mp
      (le_antisymm ((first_gap b k q p).trans_eq h) (residual_nonneg ..))
    exact ⟨he.1, by linarith [he.2.1], by linarith [he.2.2]⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rw [first_square]
    ring

theorem second_kernel (b k q p : ℝ) :
    form (1/4) b k q p = 0 ↔ k = b ∧ q = b ∧ p = 3*b := by
  constructor
  · intro h
    have he : residual 1 b k q p = 0 := by
      linarith only [h, second_gap b k q p, residual_nonneg 1 b k q p]
    simpa using (residual_zero _ _ _ _ _).mp he
  · rintro ⟨rfl,rfl,rfl⟩
    rw [second_square]
    ring

theorem interpolate (θ b k q p : ℝ) :
    form ((1-θ)*(-1/8) + θ*(1/4)) b k q p =
      (1-θ)^2*form (-1/8) b k q p + 2*θ*(1-θ)*mixed b k q p +
      θ^2*form (1/4) b k q p := by
  unfold mixed form
  ring

theorem high_gap {r : ℝ} (hr : -1/8 ≤ r) (hr' : r ≤ 1/16) (b k q p : ℝ) :
    sizeSq b k q p / 4 ≤ form r b k q p := by
  let θ := (8*r+1)/3
  have hθ : 0 ≤ θ := by unfold θ; linarith
  have hh : θ ≤ 1/2 := by unfold θ; linarith
  have hsq : 1/4 ≤ (1-θ)^2 := by nlinarith
  have hsz : 0 ≤ sizeSq b k q p := by unfold sizeSq; positivity
  have h₁ := mul_le_mul hsq (left_gap b k q p) hsz (sq_nonneg _)
  have h₂ := mul_nonneg (show 0 ≤ 2*θ*(1-θ) from
    mul_nonneg (by positivity) (by linarith))
    ((show 0 ≤ sizeSq b k q p / 4 by positivity).trans (mixed_gap b k q p))
  have h₃ := mul_nonneg (sq_nonneg θ)
    ((show 0 ≤ residual 1 b k q p / 10 from div_nonneg (residual_nonneg ..)
      (by norm_num)).trans (second_gap b k q p))
  have he := interpolate θ b k q p
  rw [show (1-θ)*(-1/8) + θ*(1/4) = r by unfold θ; ring] at he
  linarith only [he, h₁, h₂, h₃]

end
end FixT.Three
