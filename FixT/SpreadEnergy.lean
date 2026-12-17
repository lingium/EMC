module

public import FixT.SpreadSpectral
public import FixT.SpreadSlope

/-! First-degree energy in the tail and its two weighted means. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Spread
noncomputable section
variable {s i : ℕ} {V H : Edge} {T : Table}

def Y (s : ℕ) (T : Table) (V H : Edge) := first (p (s+1)) (V \ H) (signal s T H 1)
def tau (s : ℕ) (T : Table) (V H : Edge) := energy (p (s+1)) (V \ H) (signal s T H 1)
def M (s : ℕ) (T : Table) (V H : Edge) := pair (p (s+1)) (V \ H) (Y s T V H) (T.F (s+1))
def alpha (s : ℕ) (T : Table) (V H : Edge) := bern (p (s+1)) (V \ H) (T.F (s+1))
def beta (s : ℕ) (T : Table) (V H : Edge) := bern (p (s+1)) (V \ H) (tail T s H)
def W (s : ℕ) (T : Table) (V : Edge) := Cube.slope (p (s+1)) V (T.tilt (odds (s+1)))

theorem slope_split (s : ℕ) (T : Table) (H V : Edge) (i : ℕ) (k : ℝ) :
    Cube.slope (p (s+1)) V (signal s T H k) i =
      Cube.slope (p (s+1)) V (T.F (s+1)) i - k*Cube.slope (p (s+1)) V (tail T s H) i := by
  have he : diff i (signal s T H k) =
      fun A => diff i (T.F (s+1)) A - k*diff i (tail T s H) A := by
    funext A;unfold signal diff;ring
  rw [Cube.slope,he,bern_sub,bern_mul,Cube.slope,Cube.slope];ring

theorem slope_sign (hs : 3 ≤ s) (h : Standard (s+1) V T) (hH : H ⊆ V) (hi : i ∈ V \ H) :
    Cube.slope (p (s+1)) (V \ H) (T.F (s+1)) i *
      Cube.slope (p (s+1)) (V \ H) (tail T s H) i ≤ 0 := by
  obtain ⟨e,he,h₁⟩ := diff_sign hs h hH hi
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  let z := p (s+1)
  let R := (V \ H).erase i
  have hmul (f : Edge → ℝ) (e : ℝ)
      (hf : ∀ A ⊆ V \ H, 0 ≤ e*diff i f A) : 0 ≤ e*Cube.slope z (V \ H) f i := by
    rw [Cube.slope,mul_left_comm,← bern_mul]
    exact mul_nonneg (sub_nonneg.mpr hz'.le)
      ((bern_const z R 0).ge.trans (bern_le hz.le hz'.le fun A ha => hf A (ha.trans (erase_subset ..))))
  have h₀ := mul_nonneg (hmul (T.F (s+1)) e (fun A ha => (h₁ _ ha).1))
    (hmul (tail T s H) (-e) (fun A ha => (h₁ _ ha).2))
  rw [mul_mul_mul_comm,mul_neg,← sq,he] at h₀
  unfold z at h₀
  linarith only [h₀]

private theorem compare_one {x y c : ℝ} (h : x*y ≤ 0) (hc : 1 ≤ c) (hc' : c ≤ 2) :
    0 ≤ (x-1*y)*x ∧ (x-1*y)*x ≤ (x-1*y)^2 ∧
    (x-c*y)*x ≤ (x-1*y)^2 ∧
    (x-c*y)*x ≤ (x-1*y)*x + (c-1)/4*(x-1*y)^2 := by
  refine ⟨by linarith only [h,sq_nonneg x],by linarith only [h,sq_nonneg y],?_,?_⟩
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc') h,sq_nonneg y]
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (x+y))]

theorem slope_comparison (hs : 10 ≤ s) (h : Standard (s+1) V T) (hH : H ⊆ V) :
    let v := tau s T V H
    let m := M s T V H
    let x := pair (p (s+1)) (V \ H) (first (p (s+1)) (V \ H) (signal s T H (factor s))) (T.F (s+1))
    0 ≤ m ∧ m ≤ v ∧ x ≤ v ∧ x ≤ m+(factor s-1)/4*v := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs'
  obtain ⟨hl,hu,_⟩ := factor_bounds hs
  have hc : factor s ≤ 2 := by linarith
  dsimp only [M,Y,tau]
  rw [cross_first hz hz' he,cross_first hz hz' he,energy_sum hz hz' he]
  simp_rw [slope_split]
  have hh (i) (hi : i ∈ V \ H) := compare_one (slope_sign hs' h hH hi) hl hc
  refine ⟨mul_nonneg hg.le (sum_nonneg fun i hi => (hh i hi).1),
    mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => (hh i hi).2.1) hg.le,
    mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => (hh i hi).2.2.1) hg.le,?_⟩
  have hu := mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => (hh i hi).2.2.2) hg.le
  rw [sum_add_distrib,← mul_sum,mul_add,mul_left_comm (p s) ((factor s-1)/4)] at hu
  exact hu

theorem tail_identity (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (T : Table) :
    tau s T V H = p s * ∑ i ∈ V \ H, W s T V i ^ 2 := by
  obtain ⟨hz,hz',he,_⟩ := conditional_bias hs
  rw [tau,energy_sum hz hz' he]
  exact congrArg (p s * ·) (sum_congr rfl fun i hi => by rw [slope_signal hs hH hh _ hi];rfl)

theorem tail_mixed (hs : 3 ≤ s) (T : Table) (V H : Edge) :
    pair (p (s+1)) (V \ H) (Y s T V H) (tail T s H) = M s T V H - tau s T V H := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have h : pair (p (s+1)) (V \ H) (Y s T V H) (signal s T H 1) = tau s T V H :=
    first_inner hz hz' .. 
  rw [← h,M]
  simp only [pair,signal,one_mul,mul_sub,bern_sub,sub_sub_cancel]

end
end FixT.Spread
