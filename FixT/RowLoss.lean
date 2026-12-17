module

public import FixT.Penalty

/-! A rowwise perturbation estimate using only Parseval and the sign
of the differences in one coordinate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

variable {V : Edge} {t i j : ℕ} {T U : Table} {r : ℝ}

theorem coeff_subsum {z : ℝ} (hz : 0 < z) (hz' : z < 1) {I : Edge}
    (S : ℕ → Edge) (f : Edge → ℝ) (h : ∀ j ∈ I, S j ⊆ V)
    (hinj : Set.InjOn S I) :
    ∑ j ∈ I, coeff z V f (S j)^2 ≤ pair z V f f := by
  have hsub : I.image S ⊆ V.powerset := image_subset_iff.mpr fun j hj => mem_powerset.mpr (h j hj)
  rw [parseval hz hz']
  simp only [← sq]
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun X => coeff z V f X ^ 2) hsub
    (fun _ _ _ => sq_nonneg _)
  rwa [sum_image hinj] at hh

theorem pair_injective {I : Edge} (hi : i ∉ I) : Set.InjOn (fun j => ({i,j}:Edge)) I := by
  intro j hj k hk he
  have hm : j ∈ ({i,k}:Edge) := by dsimp only at he; rw [← he];simp
  exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (ne_of_mem_of_not_mem hj hi))

theorem indicator_sq {P : Edge → Prop} (t : ℕ) (V : Edge) :
    pair (p t) V (fun A => flag (P A)) (fun A => flag (P A)) = prob t V P :=
  bern_congr fun A _ => by by_cases h : P A <;> simp [flag,h]

theorem square_change (ht : 3 ≤ t) (T U : Table) (V : Edge) :
    let f := fun A => T.tilt (odds t) A - U.tilt (odds t) A
    pair (p t) V f f ≤ (1+odds t)^2*T.dist t V U := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hc := odds_gt_one ht
  have h₂ : 0 ≤ odds t := by linarith
  dsimp only
  rw [pair,Table.dist,distance,distance,← bern_add,← bern_mul]
  apply bern_le hp.le (by linarith)
  intro A _
  by_cases hb : T.B A <;> by_cases hb' : U.B A <;>
    by_cases hk : T.K A <;> by_cases hk' : U.K A <;>
    simp [Table.tilt,Table.zero,flag,hb,hb',hk,hk'] <;> nlinarith [le_abs_self (1+odds t)]

theorem tilt_bound_sq (ht : 3 ≤ t) (U : Table) (V : Edge) :
    pair (p t) V (U.tilt (odds t)) (U.tilt (odds t)) ≤ (1+odds t)^2 := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hc := odds_gt_one ht
  refine le_trans (bern_le hp.le (by linarith) ?_) (bern_const (p t) V _).le
  intro A _
  by_cases hb : U.B A <;> by_cases hk : U.K A <;> simp [Table.tilt,Table.zero,flag,hb,hk] <;> nlinarith [le_abs_self (1+odds t)]

theorem down_influence (ht : 3 ≤ t) (hd : U.Down V j) (hj : j ∈ V) :
    sd (p t)*(prob t (V.erase j) (U.dropHigh j)+prob t (V.erase j) (U.dropLow j)) ≤
      -coeff (p t) V (U.tilt (odds t)) {j} := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  rw [singleton hp (by linarith) hj,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (sd_pos hp (by linarith)).le
  rw [prob,prob,← bern_add,← neg_one_mul (bern _ _ _),← bern_mul]
  apply bern_le hp.le (by linarith)
  intro A ha
  rw [hd.tilt_diff (ha.trans (erase_subset ..)),Table.loss]
  linarith only [mul_le_mul_of_nonneg_right (odds_gt_one ht).le (flag_nonneg (U.dropLow j A))]

theorem Penalized.coordinate (ht : 3 ≤ t) (hr : 0 ≤ r)
    (h : Penalized t V T U r) (hi : i ∈ V) (hj : j ∈ V) (hu : T.Up V i) (hd : ¬ T.Up V j) :
    (max 0 (coeff (p t) V (T.tilt (odds t)) {i,j}))^2 ≤
      2*coeff (p t) V (fun A => T.tilt (odds t) A-U.tilt (odds t) A) {i,j}^2 +
      2*(r/sd (p t))^2*coeff (p t) V (U.tilt (odds t)) {j}^2 := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hs := sd_pos hp (by linarith)
  have h₁ := h.local_bound ht hr hi hj hu hd
  have h₂ := mul_le_mul_of_nonneg_left (down_influence ht (h.dec _ hj hd) hj) (div_nonneg hr hs.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hs.ne'] at h₂
  rw [coeff_sub]
  generalize coeff (p t) V (T.tilt (odds t)) {i,j} = a
  generalize coeff (p t) V (U.tilt (odds t)) {i,j} = b at *
  generalize coeff (p t) V (U.tilt (odds t)) {j} = c at *
  have hh : a ≤ (a-b) - (r/sd (p t))*c := by linarith
  rcases le_total a 0 with ha | ha
  · rw [max_eq_left ha,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_right ha]
  linarith only [pow_le_pow_left₀ ha hh 2,sq_nonneg ((a-b)+(r/sd (p t))*c)]

end
end FixT
