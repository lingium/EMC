module

public import FixT.TruncVariance

/-!
# Loss in a positive section

The marked positive point is fixed to one. A negative point in the section
has the old first coefficient plus an explicit multiple of the pair
coefficient. We retain its entire positive part as an error.
-/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Trunc
noncomputable section
variable {V A : Edge} {i j s : ℕ} {T : Table} {z : ℝ}

def restrict (T : Table) (i : ℕ) : Table :=
  ⟨fun A => T.B (insert i A),fun A => T.K (insert i A)⟩

def fall (s : ℕ) (V : Edge) (T : Table) (j : ℕ) :=
  max (-Cube.slope (p (s+1)) V (T.J s) j) 0

def defect (s : ℕ) (T : Table) (A : Edge) :=
  baseMass s * (1 - T.tilt (odds (s+1)) A)

def error (s : ℕ) (V : Edge) (T : Table) (i j : ℕ) :=
  if Cube.slope (p (s+1)) V (T.J s) j < 0 then (1-p (s+1))/p (s+1) *
    max (coeff (p (s+1)) V (T.tilt (odds (s+1))) {i,j}) 0 else 0

theorem extension_restrict (hi : i ∈ V) (h : T.Extends V) :
    (restrict T i).Extends (V.erase i) := by
  intro A ha j hj hk
  change T.B (insert i (insert j A))
  rw [insert_comm]
  exact h _ (insert_subset hi (ha.trans (erase_subset ..))) j (mem_erase.mp hj).2 hk

theorem down_restrict (hi : i ∈ V) (hd : T.Down V j) :
    (restrict T i).Down (V.erase i) j := by
  intro A ha
  have hh := hd _ (insert_subset hi (ha.trans (erase_subset ..)))
  rw [insert_comm j i] at hh
  exact hh

theorem slope_pin (hz : 0 < z) (hz' : z < 1) (hi : i ∈ V) (hj : j ∈ V)
    (hne : i ≠ j) (f : Edge → ℝ) :
    Cube.slope z (V.erase i) (fun A => f (insert i A)) j =
      Cube.slope z V f j + (1-z)/z * coeff z V f {i,j} := by
  let U := (V.erase j).erase i
  have hi' : i ∉ U := notMem_erase _ _
  have hj' : j ∉ U := notMem_mono (erase_subset ..) (notMem_erase _ _)
  have hA : insert i U = V.erase j := insert_erase (mem_erase.mpr ⟨hne,hi⟩)
  have hV : insert i (insert j U) = V := by rw [insert_comm,hA,insert_erase hj]
  have hB : (V.erase i).erase j = U := erase_right_comm ..
  have he : coeff z V f {i,j} = z*(1-z) * bern z U (diff j (diff i f)) := by
    rw [← pair_coeff hz hz' hi' hj' hne,hV]
  have hd (A : Edge) : diff j (diff i f) A =
      diff j (fun B => f (insert i B)) A - diff j f A := by unfold diff; ring
  have hm (A : Edge) : diff j f (insert i A) = diff j (fun B => f (insert i B)) A := by
    unfold diff; rw [insert_comm j i]
  rw [he,Cube.slope,Cube.slope,hB,← hA,bern_insert hi',bern_add,bern_mul,bern_mul]
  rw [funext hd,bern_sub]; simp only [hm]
  field_simp
  ring

theorem section_bound (hs : 3 ≤ s) (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j)
    (hd : T.Down V j) (hC : odds s ≤ odds (s+1)) :
    fall s V T j - error s V T i j ≤
      -Cube.slope (p (s+1)) (V.erase i) ((restrict T i).tilt (odds (s+1))) j := by
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have he := slope_pin hz hz' hi hj hne (T.tilt (odds (s+1)))
  rw [hd.weight ht] at he
  have hq := (probs ht).2.1
  have hβ : 0 ≤ T.beta (s+1) V j := mul_nonneg hq.le (prob_bounds ht _ _).1
  have hη : 0 ≤ T.eta (s+1) V j := mul_nonneg hq.le (prob_bounds ht _ _).1
  have hw : Cube.slope (p (s+1)) V (T.J s) j = -(T.beta (s+1) V j +
      odds s * T.eta (s+1) V j) := hd.weight ht _
  have h₁ := mul_le_mul_of_nonneg_left
    (le_max_left (coeff (p (s+1)) V (T.tilt (odds (s+1))) {i,j}) 0)
    (div_nonneg (sub_nonneg.mpr hz'.le) hz.le)
  by_cases hslope : Cube.slope (p (s+1)) V (T.J s) j < 0
  · rw [fall,error,ite_eq_left hslope,hw,neg_neg,max_eq_left (add_nonneg hβ (mul_nonneg (odds_pos hs).le hη))]
    change _ ≤ -Cube.slope (p (s+1)) (V.erase i) (fun A => T.tilt (odds (s+1)) (insert i A)) j
    linarith only [he,h₁,mul_le_mul_of_nonneg_right hC hη]
  rw [fall,error,ite_eq_right hslope,max_eq_right (neg_nonpos.mpr (le_of_not_gt hslope)),
    sub_zero,(down_restrict hi hd).weight ht,neg_neg]
  exact add_nonneg (mul_nonneg hq.le (prob_bounds ht _ _).1)
    (mul_nonneg (odds_pos ht).le (mul_nonneg hq.le (prob_bounds ht _ _).1))

theorem section_middle (hs : 3 ≤ s) (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j)
    (hd : T.Down V j) (he : T.Extends V) (hC : odds s ≤ odds (s+1))
    (hA : p s * odds (s+1) ≤ 1) :
    p s * (fall s V T j - error s V T i j) ≤ prob (s+1) (V.erase i) (restrict T i).middleRow := by
  have ht : 3 ≤ s+1 := by omega
  have hj' : j ∈ V.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  apply le_trans (mul_le_mul_of_nonneg_left (section_bound hs hi hj hne hd hC) (probs hs).1.le)
  rw [(down_restrict hi hd).weight ht,neg_neg]
  have hη : 0 ≤ (restrict T i).eta (s+1) (V.erase i) j :=
    mul_nonneg (probs ht).2.1.le (prob_bounds ht _ _).1
  linarith only [Table.cost_middle hs hj' (extension_restrict hi he),
    mul_le_mul_of_nonneg_right hA hη]

theorem mass_id (s : ℕ) : 1-x (s+1) = baseMass s := by simp [x,baseMass]

theorem defect_values (hs : 3 ≤ s) (hb : Below V T.K T.B) (ha : A ⊆ V) :
    0 ≤ defect s T A ∧
    defect s T A ^ 2 = defect s T A - baseMass s * x (s+1) * flag (T.middleRow A) ∧
    defect s T A ≤ (1-x s)*(1-T.J s A) := by
  have hb' := (LogComparison.group_pos hs).2
  have hc := c_pos hs
  have h₁ : baseMass s*(1+odds (s+1)) = 1 := by
    rw [odds,mass_id]
    field_simp
    linarith only [mass_id s]
  have h₂ : (1-x s)*(1+odds s) = 1 := by
    rw [odds];field_simp;ring
  have h₃ : baseMass s ≤ 1-x s := by
    rw [← mul_le_mul_iff_left₀ (LogComparison.group_pos hs).1,h₂]
    rw [← mass_id]
    apply le_of_sub_nonneg
    rcases hs.eq_or_lt with h|h
    · subst s; norm_num [x,odds,q]
    · have hh := LogComparison.rho_bounds h
      have hp := (probs hs).1
      have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) (show (4:ℝ) ≤ s by exact_mod_cast h)
      have hl : 0 ≤ rho s := by
        have hu' : p s ≤ 1/4 := hu
        linarith only [hh.1,mul_le_mul_of_nonneg_left hu' hp.le,hp,pow_nonneg hp.le 3]
      rw [rho,le_div_iff₀ hp,zero_mul,← mass_id] at hl
      exact hl
  by_cases hk : T.K A
  · simp [defect,Table.tilt,Table.J,Table.zero,Table.middleRow,flag,hk,hb A ha hk]
  by_cases h : T.B A
  · simp [defect,Table.tilt,Table.J,Table.zero,Table.middleRow,flag,hk,h]
    exact ⟨hb'.le,by rw [← mass_id]; ring,h₃⟩
  simp [defect,Table.tilt,Table.J,Table.zero,Table.middleRow,flag,hk,h,h₁,h₂]

end
end FixT.Trunc
