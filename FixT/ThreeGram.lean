module

public import FixT.ThreeTensor

/-! The Gram matrix for the three relevant directions in each support. -/

@[expose] public section

open Finset LargeKT
namespace FixT.Three
noncomputable section

def direction (S : Edge) := pureTensor S (axis 2)
def shared (S : Edge) := (1/2:ℝ) • (pureTensor S (axis 0) + pureTensor S (axis 1))
def marked (S : Edge) :=
  (1/2:ℝ) • (bend S (axis 0) (tangent 1) + bend S (axis 1) (tangent 0))

theorem mode_direction (S : Edge) : Mode S (direction S) := mode_pure S (axis_mean 2)
theorem mode_shared (S : Edge) : Mode S (shared S) :=
  ((mode_pure S (axis_mean 0)).add (mode_pure S (axis_mean 1))).smul _
theorem mode_marked (S : Edge) : Mode S (marked S) :=
  ((mode_bend S (axis_mean 0) (tangent_mean 1)).add
    (mode_bend S (axis_mean 1) (tangent_mean 0))).smul _

variable {S V : Edge}

theorem ip_direction (hs : S ⊆ V) : ip V (direction S) (direction S) = 1 := by
  simp [direction,ip_pure hs,axis_dot]

theorem ip_shared (hs : S ⊆ V) : ip V (shared S) (shared S) = alpha (corr #S) := by
  norm_num [shared,ip_smul,ip_smul',ip_add,ip_add',ip_pure hs,axis_dot,alpha,corr]
  ring

theorem ip_shared_direction (hs : S ⊆ V) : ip V (shared S) (direction S) = corr #S := by
  norm_num [shared,direction,ip_smul,ip_add,ip_pure hs,axis_dot,corr]
  ring

theorem ip_marked_direction (hs : S ⊆ V) (hn : 0 < #S) :
    ip V (marked S) (direction S) = corr #S := by
  unfold marked direction
  rw [ip_smul,ip_add,ip_bend_pure hs hn (x := 1) (by norm_num [tangent_dot,axis_dot]),
    ip_bend_pure hs hn (x := 1) (by norm_num [tangent_dot,axis_dot])]
  norm_num [axis_dot,corr]
  ring

theorem ip_marked_shared (hs : S ⊆ V) (hn : 0 < #S) :
    ip V (marked S) (shared S) = -corr #S/2 := by
  unfold marked shared
  rw [ip_smul,ip_smul',ip_add,ip_add',ip_add',
    ip_bend_pure hs hn (x := 0) (by norm_num [tangent_dot,axis_dot]),
    ip_bend_pure hs hn (x := -1) (by norm_num [tangent_dot,axis_dot]),
    ip_bend_pure hs hn (x := -1) (by norm_num [tangent_dot,axis_dot]),
    ip_bend_pure hs hn (x := 0) (by norm_num [tangent_dot,axis_dot])]
  norm_num [axis_dot,corr]
  ring

theorem ip_marked (hs : S ⊆ V) (hn : 0 < #S) :
    ip V (marked S) (marked S) = omega (corr #S) #S := by
  have hp : (0 : ℝ) < #S := Nat.cast_pos.mpr hn
  have h₀ : ip V (bend S (axis 0) (tangent 1)) (bend S (axis 0) (tangent 1)) =
      (1/3)/(#S : ℝ) := by
    rw [ip_bend hs hn (x := 1/3) (y := 0) (z := 0)] <;>
      norm_num [tangent_dot,dot_tangent,axis_dot]
  have h₁ : ip V (bend S (axis 1) (tangent 0)) (bend S (axis 1) (tangent 0)) =
      (1/3)/(#S : ℝ) := by
    rw [ip_bend hs hn (x := 1/3) (y := 0) (z := 0)] <;>
      norm_num [tangent_dot,dot_tangent,axis_dot]
  have h₂ : ip V (bend S (axis 0) (tangent 1)) (bend S (axis 1) (tangent 0)) =
      (-1/3 + (#S-1 : ℝ)) * corr #S / #S := by
    rw [ip_bend hs hn (x := -1/3) (y := -1) (z := -1)] <;>
      norm_num [tangent_dot,dot_tangent,axis_dot,corr]
  unfold marked
  rw [ip_smul,ip_smul',ip_add,ip_add',ip_add',h₀,h₁,h₂,ip_comm,h₂,omega]
  field_simp
  ring

/-- One dual vector in each mutually orthogonal support. -/
theorem bessel {I : Family} (hI : I ⊆ V.powerset) (f : TF) (H : Edge → TF)
    (hH : ∀ S ∈ I, Mode S (H S)) :
    ∑ S ∈ I, (2*ip V f (H S) - ip V (H S) (H S)) ≤ ip V f f := by
  let g := ∑ S ∈ I, H S
  have hh : ip V g g = ∑ S ∈ I, ip V (H S) (H S) := by
    unfold g
    rw [ip_sum]
    refine sum_congr rfl fun S hs => ?_
    rw [ip_sum',sum_eq_single_of_mem S hs]
    intro U hu hne
    exact (hH S hs).orthogonal (hH U hu) (mem_powerset.mp (hI hs))
      (mem_powerset.mp (hI hu)) hne.symm
  have h : 0 ≤ ip V (f + (-1:ℝ) • g) (f + (-1:ℝ) • g) :=
    avg_nonneg fun _ _ _ _ => mul_self_nonneg _
  rw [ip_add, ip_add', ip_add', ip_smul', ip_smul, ip_smul, ip_smul', ip_comm V g f] at h
  rw [sum_sub_distrib, ← mul_sum, ← ip_sum', ← hh]
  change 2 * ip V f g - ip V g g ≤ _
  linarith only [h]

def multiplier (d : ℕ) (u l h : ℝ) :=
  (4*u+corr d*l-corr d*h/2)/(4*alpha (corr d))

def test (V S : Edge) (f : TF) (l h : ℝ) : TF :=
  if S = ∅ then avg V f • direction ∅ else
    multiplier #S (ip V f (shared S)) l h • shared S +
      (-l/4) • direction S + (-h/4) • marked S

def gain (V S : Edge) (f : TF) (l h : ℝ) :=
  4 * (2 * ip V f (test V S f l h) - ip V (test V S f l h) (test V S f l h))

theorem gain_empty (V : Edge) (f : TF) (l h : ℝ) :
    gain V ∅ f l h = 4 * avg V f ^ 2 := by
  have hh : ip V f (direction ∅) = avg V f := by
    have he : direction ∅ = 1 := by funext A D; simp [direction,pureTensor,tensor]
    rw [ip,he,mul_one]
  rw [gain,test,ite_eq_left rfl,ip_smul',ip_smul,ip_smul',hh,ip_direction (empty_subset ..)]
  ring

theorem gain_total (V : Edge) (f : TF) (l h : Edge → ℝ) :
    ∑ S ∈ V.powerset, gain V S f (l S) (h S) ≤ 4 * ip V f f := by
  unfold gain
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply bessel (Subset.refl _) f (fun S => test V S f (l S) (h S))
  intro S _
  unfold test
  split
  · subst S; exact (mode_direction _).smul _
  exact (((mode_shared _).smul _).add ((mode_direction _).smul _)).add ((mode_marked _).smul _)

private theorem scalar_gain (r a w u l h g h' m : ℝ)
    (ha : 0 < a) (hm : m = (4*u+r*l-r*h/2)/(4*a)) :
    8*a*(4*(2*(m*u + (-l/4)*g + (-h/4)*h') -
      (m*(m*a + (-l/4)*r + (-h/4)*(-r/2)) +
       (-l/4)*(m*r + (-l/4)*1 + (-h/4)*r) +
       (-h/4)*(m*(-r/2) + (-l/4)*r + (-h/4)*w))) + 2*l*g + 2*h*h') =
      2*((4*u+r*l-r*h/2)^2 - a*(l^2+2*r*l*h+w*h^2)) := by
  rw [hm]
  field_simp
  ring

theorem gain_eq (hs : S ⊆ V) (hn : 0 < #S) (f : TF) (l h : ℝ) :
    8*alpha (corr #S)*(gain V S f l h + 2*l*ip V f (direction S) + 2*h*ip V f (marked S)) =
      correction (corr #S) (omega (corr #S) #S) (ip V f (shared S)) l h := by
  have ha : 0 < alpha (corr #S) := by linarith [(alpha_bounds hn).1]
  rw [gain,test,ite_eq_right (nonempty_iff_ne_empty.mp (card_pos.mp hn))]
  simp only [ip_add, ip_add',ip_smul,ip_smul', ip_direction hs, ip_shared hs, ip_marked hs hn,
    ip_comm V (direction S) (shared S), ip_comm V (direction S) (marked S),
    ip_comm V (shared S) (marked S), ip_shared_direction hs, ip_marked_direction hs hn,
    ip_marked_shared hs hn]
  exact scalar_gain _ _ _ _ _ _ _ _ _ ha rfl

end
end FixT.Three
