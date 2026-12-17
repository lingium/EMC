module

public import FixT.Conditional

/-! Spectral calculus for the conditional mean and its centered residual. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT.Cube
noncomputable section

variable {z g : ℝ} {S V : Edge} {f h : Edge → ℝ}

theorem pair_comm (z : ℝ) (V : Edge) (f h : Edge → ℝ) :
    pair z V f h = pair z V h f := bern_congr fun _ _ => mul_comm ..

theorem self_adjoint (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (V : Edge) (f h : Edge → ℝ) :
    pair z V f (disjointAvg g V h) = pair z V h (disjointAvg g V f) := by
  have hn (u) : disjointAvg g V u = noise z (-g) V u :=
    funext fun A => disjoint_noise hz hz' he V u A
  rw [hn,hn,noise_pair,noise_pair]
  exact sum_congr rfl fun _ _ => mul_right_comm ..

theorem coeff_disjoint (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (hs : S ⊆ V) (f : Edge → ℝ) :
    coeff z V (disjointAvg g V f) S = (-g)^#S * coeff z V f S := by
  change pair z V _ (chi z S) = _
  rw [pair_comm,self_adjoint hz hz' he, pair,coeff,← bern_mul]
  exact bern_congr fun A _ => by rw [disjoint_eigen he hs]; ring

theorem coeff_const (hs : S ⊆ V) (z c : ℝ) :
    coeff z V (fun _ => c) S = if S = ∅ then c else 0 := by
  by_cases he : S = ∅
  · subst S; simp [bern_const]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  rw [ite_eq_right he,coeff,bern_mul,mean_chi,prod_eq_zero hi (by simp [hs hi]),mul_zero]

theorem coeff_bit_mul (hz : 0 < z) (hz' : z < 1) (f : Edge → ℝ) (i : ℕ) (V S : Edge) :
    coeff z V (fun A => f A * bit z i A) S =
      if i ∈ S then coeff z V f (S.erase i) + (1-2*z)/sd z * coeff z V f S
      else coeff z V f (insert i S) := by
  have hb (A : Edge) : bit z i A ^ 2 = 1 + (1-2*z)/sd z * bit z i A := by
    have hd := sd_pos hz hz'
    unfold bit
    split <;> field_simp <;> rw [sd_sq hz hz'] <;> ring
  unfold coeff
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,← bern_mul,← bern_add]
    apply bern_congr
    intro A _
    have he : chi z S A = bit z i A * chi z (S.erase i) A := (mul_prod_erase _ _ hi).symm
    rw [he]
    linarith only [congrArg (fun r => f A * r * chi z (S.erase i) A) (hb A)]
  rw [ite_eq_right hi]
  exact bern_congr fun A _ => by rw [chi_insert hi,mul_assoc]

theorem orthogonal (hz : 0 < z) (hz' : z < 1) {R : Edge} (hr : R ⊆ V) (hs : S ⊆ V) :
    coeff z V (chi z R) S = if R = S then 1 else 0 := by
  induction R using Finset.induction_on generalizing S with
  | empty =>
    rw [show chi z ∅ = (fun _ => 1) from funext (chi_empty z),coeff_const hs]
    simp [eq_comm]
  | @insert i R hi ih =>
    have hiv := hr (mem_insert_self ..)
    have hr' := (subset_insert i R).trans hr
    have hc : chi z (insert i R) = fun A => chi z R A * bit z i A :=
      funext fun A => (chi_insert hi z A).trans (mul_comm ..)
    rw [hc,coeff_bit_mul hz hz']
    split
    · rename_i h
      have hne : R ≠ S := by rintro rfl; contradiction
      have hiff : R = S.erase i ↔ insert i R = S := by
        constructor
        · intro he; rw [he,insert_erase h]
        · rintro rfl; rw [erase_insert hi]
      rw [ih hr' ((erase_subset ..).trans hs),ih hr' hs,ite_eq_right hne,mul_zero,add_zero]
      simp only [hiff]
    · rename_i h
      have hne : insert i R ≠ S := fun he => h (he ▸ mem_insert_self ..)
      have hne' : R ≠ insert i S := fun he => hi (he.symm ▸ mem_insert_self ..)
      rw [ih hr' (insert_subset hiv hs),ite_eq_right hne,ite_eq_right hne']

def spectral (z : ℝ) (V : Edge) (m : ℕ → ℝ) (f : Edge → ℝ) (A : Edge) :=
  ∑ S ∈ V.powerset, m #S * coeff z V f S * chi z S A

theorem coeff_spectral (hz : 0 < z) (hz' : z < 1) (hs : S ⊆ V) (m : ℕ → ℝ)
    (f : Edge → ℝ) :
    coeff z V (spectral z V m f) S = m #S * coeff z V f S := by
  have hh (h : Edge → Edge → ℝ) :
      coeff z V (fun A => ∑ R ∈ V.powerset, h R A) S =
        ∑ R ∈ V.powerset, coeff z V (h R) S := by
    unfold coeff
    simp only [sum_mul]
    exact bern_sum z V _ (fun R A => h R A * chi z S A)
  unfold spectral
  rw [hh]
  simp_rw [coeff_mul]
  rw [sum_eq_single_of_mem S (mem_powerset.mpr hs)]
  · rw [orthogonal hz hz' hs hs,ite_eq_left rfl,mul_one]
  intro R hr hne
  rw [orthogonal hz hz' (mem_powerset.mp hr) hs,ite_eq_right hne,mul_zero]

theorem spectral_pair (hz : 0 < z) (hz' : z < 1) (V : Edge) (m : ℕ → ℝ)
    (f h : Edge → ℝ) :
    pair z V f (spectral z V m h) =
      ∑ S ∈ V.powerset, m #S * coeff z V f S * coeff z V h S := by
  rw [parseval hz hz']
  exact sum_congr rfl fun S hs => by rw [coeff_spectral hz hz' (mem_powerset.mp hs)]; ring

end
end FixT.Cube
