module

public import FixT.Score

/-! Linear functions in the normalization taking values 1 and -g. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT.Cube
noncomputable section
variable {g z : ℝ} {V A : Edge} {i : ℕ}

def zeta (g : ℝ) (i : ℕ) (A : Edge) := if i ∈ A then 1 else -g
def lin (g : ℝ) (V : Edge) (w : ℕ → ℝ) (A : Edge) := ∑ i ∈ V, w i * zeta g i A
def slope (z : ℝ) (V : Edge) (f : Edge → ℝ) (i : ℕ) :=
  (1-z) * bern z (V.erase i) (diff i f)

theorem zeta_bit (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z) (i : ℕ) (A : Edge) :
    zeta g i A = sd z / (1-z) * bit z i A := by
  have h := sd_pos hz hz'
  have h' := sub_pos.mpr hz'
  unfold zeta bit
  split
  · field_simp
  · field_simp; linarith

theorem sum_singleton (V : Edge) (f : Edge → ℝ) :
    ∑ S ∈ V.powerset, (if #S = 1 then f S else 0) = ∑ i ∈ V, f {i} := by
  rw [← sum_filter]
  refine (sum_bij (fun i _ => ({i} : Edge)) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · exact fun i hi => mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),card_singleton i⟩
  · simp
  · intro S hs
    obtain ⟨hsv,hc⟩ := mem_filter.mp hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    exact ⟨i,singleton_subset_iff.mp (mem_powerset.mp hsv),rfl⟩

theorem first_eq_lin (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z) (V : Edge)
    (f : Edge → ℝ) : first z V f = lin g V (slope z V f) := by
  funext A
  unfold first spectral lin
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_singleton V (fun S => coeff z V f S * chi z S A)]
  refine sum_congr rfl fun i hi => ?_
  have hp := sub_pos.mpr hz'
  rw [singleton hz hz' hi,zeta_bit hz hz' he,slope,chi,prod_singleton]
  field_simp

theorem energy_sum (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z) (V : Edge)
    (f : Edge → ℝ) : energy z V f = g * ∑ i ∈ V, slope z V f i ^ 2 := by
  rw [energy_eq hz hz',sum_singleton V (fun S => coeff z V f S ^ 2),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [singleton hz hz' hi,slope,mul_pow,sd_sq hz hz',mul_pow]
  linear_combination -(1-z)*(bern z (V.erase i) (diff i f))^2 * he

theorem lin_parts (hi : i ∉ V) (ha : A ⊆ V) (w : ℕ → ℝ) (g : ℝ) :
    lin g (insert i V) w A = lin g V w A - g * w i ∧
    lin g (insert i V) w (insert i A) = lin g V w A + w i := by
  have he : lin g V w (insert i A) = lin g V w A := by
    exact sum_congr rfl fun j hj => by simp [zeta,ne_of_mem_of_not_mem hj hi]
  have hiA := notMem_mono ha hi
  unfold lin at *
  rw [sum_insert hi,sum_insert hi,he]
  simp only [zeta,ite_eq_right hiA,mem_insert_self,ite_true]
  constructor <;> ring

theorem lin_integrate (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z) (V : Edge)
    (w : ℕ → ℝ) (f : Edge → ℝ) :
    pair z V (lin g V w) f =
      z * ∑ i ∈ V, w i * bern z (V.erase i) (diff i f) := by
  rw [pair]
  unfold lin
  simp_rw [sum_mul]
  rw [bern_sum z V V (fun i A => w i * zeta g i A * f A),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hd := sd_pos hz hz'
  have hq := sub_pos.mpr hz'
  have hlin : bern z V (fun A => w i * zeta g i A * f A) =
      w i * (sd z/(1-z)) * coeff z V f {i} := by
    rw [coeff,← bern_mul]
    exact bern_congr fun A _ => by rw [zeta_bit hz hz' he,chi,prod_singleton]; ring
  rw [hlin,singleton hz hz' hi]
  field_simp
  rw [sd_sq hz hz']
  ring

end
end FixT.Cube
