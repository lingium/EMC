module

public import FixT.ThreeProduct

/-! Products with one marked coordinate and their Gram entries. -/

@[expose] public section

open Finset LargeKT
namespace FixT.Three
noncomputable section

def pureTensor (S : Edge) (a : Local) := tensor S fun _ => a
def mark (S : Edge) (a b : Local) (i : ℕ) := tensor S fun j => if j = i then b else a
def bend (S : Edge) (a b : Local) := (#S : ℝ)⁻¹ • ∑ i ∈ S, mark S a b i

variable {S V : Edge} {a b c e : Local} {x y z : ℝ}

theorem mode_pure (S : Edge) (ha : localMean a = 0) : Mode S (pureTensor S a) :=
  tensor_mode S _ (fun _ _ => ha)

theorem mode_bend (S : Edge) (ha : localMean a = 0) (hb : localMean b = 0) :
    Mode S (bend S a b) := by
  apply Mode.smul
  apply Mode.sum
  intro i _
  apply tensor_mode
  intro j _
  split <;> assumption

theorem ip_pure (hs : S ⊆ V) (a b : Local) :
    ip V (pureTensor S a) (pureTensor S b) = dot a b ^ #S := by
  rw [pureTensor,pureTensor,ip_tensor hs,prod_const]

theorem mark_eq {i : ℕ} (hi : i ∈ S) (a b : Local) (A D : Edge) :
    mark S a b i A D = b (colour A D i) * pureTensor (S.erase i) a A D := by
  unfold mark tensor pureTensor
  rw [← mul_prod_erase _ _ hi]
  simp only [ite_true,tensor]
  congr 1
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]

theorem ip_bend_pure (hs : S ⊆ V) (hn : 0 < #S) (h : dot b c = x * dot a c) :
    ip V (bend S a b) (pureTensor S c) = x * dot a c ^ #S := by
  have he (i : ℕ) (hi : i ∈ S) :
      ip V (mark S a b i) (pureTensor S c) = x * dot a c ^ #S := by
    rw [mark,pureTensor,ip_tensor hs,← prod_const]
    calc
      _ = ∏ j ∈ S, (if j = i then x else 1)*dot a c := by
        apply prod_congr rfl
        intro j _
        split <;> simp [h]
      _ = _ := by rw [prod_mul_distrib,prod_ite_eq',ite_eq_left hi]
  rw [bend,ip_smul,ip_sum,sum_congr rfl he,sum_const,nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']

theorem ip_bend (hs : S ⊆ V) (hn : 0 < #S)
    (hx : dot b e = x * dot a c) (hy : dot b c = y * dot a c)
    (hz : dot a e = z * dot a c) :
    ip V (bend S a b) (bend S c e) =
      (x + (#S-1 : ℝ)*y*z) * dot a c ^ #S / #S := by
  have he (i : ℕ) (hi : i ∈ S) :
      ∑ j ∈ S, ip V (mark S a b i) (mark S c e j) =
        (x + (#S-1 : ℝ)*y*z) * dot a c ^ #S := by
    have hd : ip V (mark S a b i) (mark S c e i) = x * dot a c ^ #S := by
      rw [mark,mark,ip_tensor hs,← prod_const]
      calc
        _ = ∏ j ∈ S, (if j = i then x else 1)*dot a c := by
          apply prod_congr rfl
          intro j _
          split <;> simp [hx]
        _ = _ := by rw [prod_mul_distrib,prod_ite_eq',ite_eq_left hi]
    have hoff (j : ℕ) (hj : j ∈ S.erase i) :
        ip V (mark S a b i) (mark S c e j) = y*z * dot a c ^ #S := by
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      rw [mark,mark,ip_tensor hs,← prod_const]
      calc
        _ = ∏ l ∈ S, ((if l = i then y else 1)*(if l = j then z else 1))*dot a c := by
          apply prod_congr rfl
          intro l _
          split_ifs <;> first | simp [hy,hz] | grind
        _ = _ := by
          rw [prod_mul_distrib,prod_mul_distrib,prod_ite_eq',prod_ite_eq',ite_eq_left hi,
            ite_eq_left hj]
    rw [← add_sum_erase _ _ hi,hd,sum_congr rfl hoff,sum_const,nsmul_eq_mul,card_erase_of_mem hi,
      Nat.cast_sub hn,Nat.cast_one]
    ring
  have hp : (0:ℝ) < #S := Nat.cast_pos.mpr hn
  rw [bend,bend,ip_smul,ip_smul',ip_sum]
  simp_rw [ip_sum']
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  field_simp

/-- The single-coordinate functions are given using the same normalisation
as the biased Fourier coefficients on subsets. -/
def axis (c j : Fin 3) : ℝ := ((if j = c then 1 else 0) - p 3) / Cube.sd (p 3)
def tangent (c j : Fin 3) := (axis c j - axis 2 j)/3

theorem axis_mean (c : Fin 3) : localMean (axis c) = 0 := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [localMean,axis,p] <;> ring

theorem tangent_mean (c : Fin 3) : localMean (tangent c) = 0 := by
  have he := axis_mean c
  have hh := axis_mean 2
  unfold localMean tangent at *
  linarith

theorem axis_dot (i j : Fin 3) : dot (axis i) (axis j) = if i = j then 1 else -1/2 := by
  have hp : 0 < p 3 := by norm_num [p]
  have hq : p 3 < 1 := by norm_num [p]
  have hs := Cube.sd_pos hp hq
  have hsq := Cube.sd_sq hp hq
  rw [show p 3 = 1/3 by norm_num [p]] at hs hsq
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [dot, localMean,axis,p] <;> field_simp <;> linarith

theorem tangent_dot (i : Fin 3) (b : Local) :
    dot (tangent i) b = (dot (axis i) b - dot (axis 2) b)/3 := by
  simp only [dot,localMean,Pi.mul_apply,tangent]
  ring

theorem dot_tangent (a : Local) (j : Fin 3) :
    dot a (tangent j) = (dot a (axis j) - dot a (axis 2))/3 := by
  simp only [dot,localMean,Pi.mul_apply,tangent]
  ring

end
end FixT.Three
