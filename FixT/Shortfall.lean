module

public import FixT.WeightedEstimate
public import FixT.Center

/-! Mean and second moment of the shortfall on high rows. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube

namespace FixT
noncomputable section
variable {s : ℕ} {T : Table} {V : Edge} {a : ℝ}

def Table.mid (T : Table) (X : Edge) := flag (T.middleRow X)

theorem Table.Z_middle (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    {X : Edge} (hx : X ⊆ V) (hk : T.K X) :
    disjointAvg (p s) V T.mid X ≤ T.Z s V X := by
  obtain ⟨hg,hq,h⟩ := probs hs
  refine le_trans ?_ (z_upgrade hs hu ht.legal ht.nested hx hk)
  apply bern_le hg.le (by linarith)
  intro A _
  exact le_add_of_nonneg_right (mul_nonneg (odds_pos hs).le (flag_nonneg _))

def Table.missing (T : Table) (s : ℕ) (V : Edge) (X : Edge) :=
  flag (T.K X) * max 0 ((1+midpoint (p s))/10-T.Z s V X)

theorem missing_point (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (ha : 1/10 ≤ a) (he : bern (p (s+1)) V T.mid = a) {X : Edge} (hx : X ⊆ V) :
    0 ≤ T.missing s V X ∧
      10*a*T.missing s V X ≤ max 0 (-remainder (p (s+1)) (p s) V T.mid X) := by
  refine ⟨mul_nonneg (flag_nonneg _) (le_max_left ..),?_⟩
  unfold Table.missing
  by_cases hk : T.K X
  · have hm : T.mid X = 0 := flag_not _ (fun h => h.2 hk)
    have hz := z_nonneg hs hu ht.legal ht.nested hx (ht.nested X hx hk)
    have hZ := Table.Z_middle hs hu ht hx hk
    rw [flag_of _ hk,one_mul,remainder,hm,he,mul_zero,add_zero]
    rcases le_total ((1+midpoint (p s))/10) (T.Z s V X) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
      exact le_max_left ..
    rw [max_eq_right (sub_nonneg.mpr h)]
    exact le_max_of_le_right (by linarith only [hZ,mul_nonneg (by linarith : 0 ≤ 10*a-1) hz])
  · rw [flag_not _ hk,zero_mul,mul_zero]
    exact le_max_left ..

theorem missing_average (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (ha : 1/10 ≤ a) (ha' : a ≤ 8/10) (he : bern (p (s+1)) V T.mid = a) :
    let z := p (s+1)
    let g := p s
    let D := T.missing s V
    2*bern z V D ≤ g*(1+g)/6*(1-a) ∧
      bern z V (fun X => D X^2) ≤ g^2*(1+g)^2/(400*a)*(1-a) := by
  obtain ⟨hz,hz',hgz,hg,hg'⟩ := conditional_bias hs
  let z := p (s+1)
  let g := p s
  let R := remainder z g V T.mid
  let D := T.missing s V
  have hpos : 0 < a := by linarith
  have h₁ : bern z V (fun X => (20*a)*D X) ≤ bern z V (fun X => |R X|-R X) := by
    apply bern_le hz.le hz'.le
    intro X hx
    have hh : 10*a*D X ≤ max 0 (-R X) := (missing_point hs hu ht ha he hx).2
    rcases le_total (R X) 0 with h | h
    · rw [max_eq_right (by linarith)] at hh
      rw [abs_of_nonpos h]; linarith
    · rw [max_eq_left (by linarith)] at hh
      rw [abs_of_nonneg h]; linarith
  have h₂ : bern z V (fun X => (10*a)^2*(D X)^2) ≤ pair z V R R := by
    apply bern_le hz.le hz'.le
    intro X hx
    obtain ⟨hl,hh⟩ := missing_point hs hu ht ha he hx
    have hh' : 10*a*D X ≤ |R X| :=
      hh.trans (max_le (abs_nonneg _) (neg_le_abs _))
    rw [← mul_pow,← sq (R X),← sq_abs (R X)]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) hl) hh' _
  have hM : pair z V T.mid T.mid = a := by
    refine Eq.trans (bern_congr ?_) he
    intro A _
    unfold Table.mid flag
    split <;> norm_num
  have hr : pair z V R R ≤ (width g)^2*(a-a^2) := by
    have h := remainder_sq hz hz' hgz hg.le hg' V T.mid
    rw [variance,hM,he] at h
    exact h
  rw [bern_mul,bern_sub,show bern z V R = 0 from remainder_mean hz hz' hgz ..,sub_zero] at h₁
  rw [bern_mul] at h₂
  have h₃ := (bern_abs_sq hz hz' V R).trans hr
  have hw : 0 < width g := by unfold width g; positivity
  have hal : 9/100 ≤ a*(1-a) := by nlinarith
  have h₄ : bern z V (fun X => |R X|) ≤ width g*(10/3)*(a*(1-a)) := by
    refine (le_abs_self _).trans ?_
    rw [← abs_of_nonneg (show 0 ≤ width g*(10/3)*(a*(1-a)) by
      have := sub_nonneg.mpr (by linarith : a ≤ 1); positivity),← sq_le_sq]
    refine h₃.trans ?_
    linarith only [mul_nonneg (sq_nonneg (width g)) (mul_nonneg
      (show 0 ≤ a*(1-a) by linarith) (sub_nonneg.mpr hal))]
  change 2*bern z V D ≤ g*(1+g)/6*(1-a) ∧
      bern z V (fun X => D X^2) ≤ g^2*(1+g)^2/(400*a)*(1-a)
  unfold width at h₄ hr
  constructor
  · apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [h₁,h₄]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [h₂,hr]

end
end FixT
