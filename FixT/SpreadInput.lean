module

public import FixT.MergeLimit
public import FixT.VarianceLimit

/-! Head selection and the part of the merge estimate used in the last step. -/

@[expose] public section
open Finset Filter LargeKT LargeKT.Bridge FixT.Cube

namespace FixT
noncomputable section

variable {s : ℕ}

namespace Chain
variable (b : Chain s)

def rawSlope (n : ℕ) := Cube.slope (p (s+1)) (b.V n) ((b.T n).J s)

def fullSlope (n : ℕ) := Cube.slope (p (s+1)) (b.V n) ((b.T n).tilt (odds (s+1)))

def pairRow (n i : ℕ) :=
  ∑ j ∈ (b.V n).erase i with b.rawSlope n j < 0,
    (max 0 (coeff (p (s+1)) (b.V n) ((b.T n).tilt (odds (s+1))) {i,j}))^2

def MergeSmall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in along, ∀ i ∈ b.V n,
    1/2 ≤ b.rawSlope n i → b.pairRow n i ≤ ε

structure Heads where
  H : ℕ → Edge
  i : ℕ → ℕ
  α : ℝ
  θ : ℝ
  sub : ∀ᶠ n in along, H n ⊆ b.V n
  size : ∀ᶠ n in along, #(H n) = s
  inc : ∀ᶠ n in along, ∀ j ∈ H n, (b.T n).Up (b.V n) j
  nonneg : 0 ≤ θ
  place : 0 < θ → ∀ᶠ n in along, i n ∈ b.V n \ H n
  up : 0 < θ → ∀ᶠ n in along, (b.T n).Up (b.V n) (i n)
  head : 0 < θ → ∀ᶠ n in along, ∀ j ∈ H n, b.fullSlope n (i n) ≤ b.fullSlope n j
  mass : Converges (fun n => bern (p (s+1)) (b.V n \ H n) ((b.T n).F (s+1))) α
  lower : 4*p (s+1)/7 ≤ α
  pivot : 0 < θ → Converges (fun n => b.fullSlope n (i n)) θ
  limit : θ ≤ x (s+1)
  tail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in along,
    ∀ j ∈ b.V n \ H n, b.fullSlope n j ≤ θ+ε

end Chain
end
end FixT
