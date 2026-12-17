module

public import FixT.CapNegative

/-! Mixed coordinate contributions for the weighted quartic. They are kept
undivided, so no convention is needed at vanishing Fourier coefficients. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

variable {s i : ℕ} {V A : Edge} {T : Table} {θ : ℝ}

namespace Table

def rate (T : Table) (s : ℕ) (V : Edge) (θ : ℝ) (i : ℕ) :=
  Cube.slope (p (s+1)) V (fun A => (T.J s A+θ*(1-p s)*T.mid A)*T.Z s V A) i

theorem cross_derivative (hs : 3 ≤ s) (hi : i ∈ V) (T : Table) (f : Edge → ℝ) :
    let z := p (s+1)
    let W := V.erase i
    bern z W (diff i (fun A => f A*T.Z s V A)) =
      pair z W (diff i f) (fun A => T.Z s V (insert i A)) +
      pair z W (diff i (T.J s)) (disjointAvg (p s) W f) := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  dsimp only
  rw [self_adjoint hz hz' he (V.erase i) (diff i (T.J s)) f,pair,pair,← bern_add]
  apply bern_congr
  intro A ha
  have hh := response_diff hg (notMem_erase i V) ha (T.J s)
  rw [insert_erase hi] at hh
  change diff i (T.Z s V) A = _ at hh
  rw [← hh]
  unfold diff
  ring

theorem weighted_derivative (hs : 3 ≤ s) (hi : i ∈ V) (T : Table) (θ : ℝ) :
    let z := p (s+1)
    let W := V.erase i
    T.rate s V θ i = (1-p s)*q (s+1) *
      (pair z W (fun A => diff i (T.J s) A+θ*diff i T.mid A) (fun A => T.Z s V (insert i A)) +
       θ*pair z W (diff i (T.J s)) (disjointAvg (p s) W T.mid)) := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  let z := p (s+1)
  let W := V.erase i
  let Z := fun A => T.Z s V (insert i A)
  have h₁ := section_pair hz hz' he hg (notMem_erase i V) (T.J s)
  rw [insert_erase hi] at h₁
  change bern z W (diff i (fun A => T.J s A*T.Z s V A)) = (1-p s)*pair z W (diff i (T.J s)) Z at h₁
  have h₂ := cross_derivative hs hi T T.mid
  have hdist :
      diff i (fun A => (T.J s A+θ*(1-p s)*T.mid A)*T.Z s V A) =
      fun A => diff i (fun A => T.J s A*T.Z s V A) A +
      θ*(1-p s)*diff i (fun A => T.mid A*T.Z s V A) A := by
    funext A; unfold diff; ring
  have hd : pair z W (fun A => diff i (T.J s) A+θ*diff i T.mid A) Z =
      pair z W (diff i (T.J s)) Z + θ*pair z W (diff i T.mid) Z := by
    simp only [pair,add_mul,mul_assoc,bern_add,bern_mul]
  dsimp only at h₂ ⊢
  unfold rate Cube.slope
  rw [hdist,bern_add,bern_mul,h₁,h₂,hd,
    show 1-p (s+1) = q (s+1) by linarith [(probs (show 3 ≤ s+1 by omega)).2.2]]
  unfold z W Z
  ring

theorem Down.rate_upper (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    let W := V.erase i
    T.rate s V θ i ≤ (1-p s)*q (s+1) * (odds s *
      pair (p (s+1)) W (T.dies i) (disjointAvg (p s) W (T.loss (odds s) i))) := by
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  have hq := (probs (by omega : 3 ≤ s+1)).2.1
  have hc := odds_pos hs
  let W := V.erase i
  let z := p (s+1)
  let C := odds s
  let N := T.loss C i
  let L := disjointAvg (p s) W N
  let H := T.dies i
  let Z := fun A => T.Z s V (insert i A)
  have h₁ : pair z W (fun A => diff i (T.J s) A+θ*diff i T.mid A) Z ≤
      (C+θ)*pair z W H L := by
    rw [pair,pair,← bern_mul]
    apply bern_le hz.le hz'.le
    intro A ha
    have ha' := ha.trans (erase_subset ..)
    have hN : diff i (T.J s) A = -(T.falls i A + C*H A) := hd.tilt_diff ha' _
    have hM : diff i T.mid A = T.falls i A - H A := by
      obtain ⟨h₀,h₁⟩ := hd.split_M ht hi ha
      rw [diff,h₀,h₁]; unfold H; ring
    have hE : 0 ≤ T.falls i A * Z A := by
      by_cases h : T.dropHigh i A
      · exact mul_nonneg (flag_nonneg _) (z_nonneg hs hu ht.legal ht.nested
          (insert_subset hi ha') (ht.extend _ ha' i hi h.1))
      · rw [show T.falls i A = 0 from flag_not _ h, zero_mul]
    have hH : 0 ≤ H A*(Z A + L A) := by
      by_cases h : T.dropLow i A
      · have hh : Z A = T.Z s V A - L A := hd.Z_diff hs hi ha
        rw [hh,sub_add_cancel]
        exact mul_nonneg (flag_nonneg _) (z_nonneg hs hu ht.legal ht.nested ha' h.1)
      rw [show H A = 0 from flag_not _ h,zero_mul]
    rw [hN,hM]
    linarith only [mul_nonneg (sub_nonneg.mpr hθ') hE,
      mul_nonneg (add_nonneg (show 0 ≤ C from hc.le) hθ) hH]
  have h₂ : pair z W (diff i (T.J s)) (disjointAvg (p s) W T.mid) ≤ -pair z W H L := by
    unfold L
    rw [self_adjoint hz hz' he W H N,pair,pair,← neg_one_mul (bern _ _ _),← bern_mul]
    apply bern_le hz.le hz'.le
    intro A ha
    have hN : diff i (T.J s) A = -N A := hd.tilt_diff (ha.trans (erase_subset ..)) _
    have hM : disjointAvg (p s) W H A ≤ disjointAvg (p s) W T.mid A := by
      apply bern_le hg.le hg'
      intro B hb
      exact flag_mono fun h => ⟨h.1,mt (ht.extend B (hb.trans ((sdiff_subset ..).trans
        (erase_subset ..))) i hi) h.2⟩
    have hpos : 0 ≤ N A := add_nonneg (flag_nonneg _) (mul_nonneg hc.le (flag_nonneg _))
    rw [hN,neg_mul,neg_one_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hM hpos)
  dsimp only
  rw [weighted_derivative hs hi]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hg') hq.le)
  change _ + θ*pair z W (diff i (T.J s)) (disjointAvg (p s) W T.mid) ≤ C*pair z W H L
  dsimp only [z,W,C,Z,L,N,H] at h₁ h₂ ⊢
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hθ]

end Table
end
end FixT
