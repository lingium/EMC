module

public import FixT.SpreadMoment

/-! Restricting the tail to the next positive coordinate. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Spread
noncomputable section
variable {s i j : ℕ} {V H : Edge} {T : Table}

theorem section_slope (hs : 10 ≤ s) (h : Standard (s+1) V T) (hH : H ⊆ V)
    (hi : i ∈ V \ H) (hj : j ∈ (V \ H).erase i) :
    q (s+1)^2 * Cube.slope (p (s+1)) ((V \ H).erase i) (signal s T H (factor s)) j ^ 2 ≤
      factor s^2 * Cube.slope (p (s+1)) (V \ H) (signal s T H 1) j ^ 2 := by
  let R := V \ H
  let p₀ := p (s+1)
  let q₀ := q (s+1)
  let c := factor s
  let U := (R.erase i).erase j
  obtain ⟨hne,hjR⟩ := mem_erase.mp hj
  have hs' : 3 ≤ s := by omega
  obtain ⟨hz,hz',_⟩ := conditional_bias hs'
  obtain ⟨e,he,hh⟩ := diff_sign hs' h hH hjR
  have hc : 1 ≤ c := (factor_bounds hs).1
  have hq : 0 < q₀ := (probs (by omega : 3 ≤ s+1)).2.1
  have hq' : 1-p₀ = q₀ := by unfold p₀ q₀;linarith [(probs (by omega : 3 ≤ s+1)).2.2]
  let D := fun k => diff j (signal s T H k)
  have hde (A : Edge) (ha : A ⊆ R) :
      0 ≤ e*D 1 A ∧ 0 ≤ e*D c A ∧ e*D c A ≤ c*(e*D 1 A) := by
    obtain ⟨h₁,h₂⟩ := hh A ha
    have h₃ := mul_nonneg (sub_nonneg.mpr hc) h₁
    have h₄ := mul_nonneg (zero_le_one.trans hc) h₂
    unfold D diff signal at *
    constructor
    · linarith only [h₁,h₂]
    exact ⟨by linarith only [h₁,h₄],by linarith only [h₃]⟩
  have hi' : i ∉ U := notMem_mono (erase_subset ..) (notMem_erase _ _)
  have heq : insert i U = R.erase j := by
    unfold U
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hne.symm,hi⟩)]
  have hsub : U ⊆ R := (erase_subset ..).trans (erase_subset ..)
  have h₁ : 0 ≤ e*bern p₀ U (D c) := by
    rw [← bern_mul]
    exact (bern_const p₀ U 0).ge.trans (bern_le hz.le hz'.le
      fun A ha => (hde A (ha.trans hsub)).2.1)
  have h₂ : q₀*(e*bern p₀ U (D c)) ≤ c*(e*bern p₀ (R.erase j) (D 1)) := by
    rw [← heq,bern_insert hi',hq',← bern_mul,← bern_mul,← bern_mul,← bern_mul]
    apply bern_le hz.le hz'.le
    intro A ha
    have hA := ha.trans hsub
    have h₁ := mul_nonneg (show 0 ≤ c*p₀ from mul_nonneg (zero_le_one.trans hc) hz.le)
      (hde (insert i A) (insert_subset hi hA)).1
    linarith only [h₁,mul_le_mul_of_nonneg_left (hde A hA).2.2 hq.le]
  have h₃ := pow_le_pow_left₀ (mul_nonneg hq.le h₁) h₂ 2
  simp only [mul_pow,he,one_mul] at h₃
  unfold Cube.slope
  rw [show 1-p (s+1) = q₀ from hq']
  simp only [mul_pow]
  unfold R U p₀ D at *
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg q₀)]

theorem section_energy (hs : 10 ≤ s) (h : Standard (s+1) V T) (hH : H ⊆ V)
    (hh : #H = s) (hi : i ∈ V \ H) :
    q (s+1)^2 * energy (p (s+1)) ((V \ H).erase i) (signal s T H (factor s)) ≤
      factor s^2 * (tau s T V H - p s*W s T V i ^2) := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias (by omega : 3 ≤ s)
  have hk := sum_le_sum (s := (V \ H).erase i) fun j hj => section_slope hs h hH hi hj
  rw [← mul_sum,← mul_sum,sum_erase_eq_sub (f := fun j => Cube.slope (p (s+1)) (V \ H) (signal s T H 1) j ^ 2) hi,
    slope_signal (by omega : 3 ≤ s) hH hh _ hi] at hk
  rw [energy_sum hz hz' he,tau,energy_sum hz hz' he]
  unfold W
  linarith only [mul_le_mul_of_nonneg_left hk hg.le]

theorem section_var (hs : 10 ≤ s) (h : Standard (s+1) V T) (hH : H ⊆ V)
    (hh : #H = s) (hinc : ∀ j ∈ H, T.Up V j) (hi : i ∈ V \ H) :
    let f := fun A => response s T V H (insert i A)
    q (s+1)^2 * Cube.variance (p (s+1)) ((V \ H).erase i) f ≤
      factor s^2 * (tau s T V H - p s*W s T V i ^2) +
      p s^2 * q (s+1)*(alpha s T V H+factor s^2*odds (s+1)*beta s T V H) := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs'
  have hq := (probs (by omega : 3 ≤ s+1)).2.1
  let R := V \ H
  let U := R.erase i
  let G := signal s T H (factor s)
  let z := p (s+1)
  let g := p s
  have ha := signal_second hs' hH hh hinc (zero_le_one.trans (factor_bounds hs).1)
  have h₁ : q (s+1)*pair z U G G ≤ pair z R G G := by
    have hq' : q (s+1) = 1-z := by unfold z;linarith [(probs (by omega : 3 ≤ s+1)).2.2]
    rw [pair,pair,hq',← bern_mul]
    conv_rhs => rw [← insert_erase (show i ∈ R from hi),bern_insert (notMem_erase _ _)]
    exact bern_le hz.le hz'.le fun A _ =>
      le_add_of_nonneg_right (mul_nonneg hz.le (mul_self_nonneg _))
  have h₂ : (fun A => response s T V H (insert i A)) = Cube.response g U G := by
    funext A
    have hid : R \ insert i A = U \ A := by ext; simp [U];tauto
    change -bern g (R \ insert i A) G/g = -bern g (U \ A) G/g
    rw [hid]
  dsimp only
  rw [h₂]
  have h₃ := section_energy hs h hH hh hi
  apply le_trans (mul_le_mul_of_nonneg_left (response_variance hz hz' hg hg' he U G) (sq_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_left (h₁.trans ha) (mul_nonneg (sq_nonneg g) hq.le)
  unfold G U R z g at *
  linarith only [h₃,h₄]

end
end FixT.Spread
