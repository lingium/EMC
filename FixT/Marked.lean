module

public import FixT.Shortfall
public import FixT.Chain

/-! Fix one decreasing coordinate and compare the four nonzero sections. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube

namespace FixT
noncomputable section
variable {T : Table} {V A : Edge} {s i : ℕ}

theorem disjoint_mean {z g : ℝ} (hz : 0 < z) (hz' : z < 1) (he : g*(1-z) = z)
    (V : Edge) (f : Edge → ℝ) : bern z V (disjointAvg g V f) = bern z V f := by
  simpa using coeff_disjoint hz hz' he (empty_subset V) f

namespace Table

def sameMid (T : Table) (i : ℕ) (A : Edge) :=
  flag (T.middleRow A ∧ T.middleRow (insert i A))

theorem increment_lower (hs : 3 ≤ s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) (ha : A ⊆ V.erase i) :
    T.loss (odds s) i A + T.sameMid i A ≤ T.increment s (insert i A) := by
  have hai := ha.trans (erase_subset ..)
  have hiA := notMem_mono ha (notMem_erase i V)
  have h₁ := ht.nested A hai
  have h₂ := ht.extend A hai i hi
  obtain ⟨hB,hK⟩ := hd _ hai
  have h₃ : T.dropLow i A → T.boundary (insert i A) := fun h =>
    ⟨h.2,i,mem_insert_self ..,by rw [erase_insert hiA]; exact h.1⟩
  have h₄ : flag (T.dropHigh i A) + T.sameMid i A ≤ flag (T.middleRow (insert i A)) := by
    by_cases hk : T.K A
    · have hn : ¬ (T.middleRow A ∧ T.middleRow (insert i A)) := fun h => h.1.2 hk
      rw [sameMid,flag_not _ hn,add_zero]
      exact flag_mono fun h => ⟨h₂ hk,h.2⟩
    have hn : ¬T.dropHigh i A := fun h => hk h.1
    rw [flag_not _ hn,zero_add]
    exact flag_mono And.right
  have h₅ := mul_le_mul_of_nonneg_left (flag_mono h₃) (odds_pos hs).le
  rw [loss,add_right_comm]
  exact add_le_add h₄ h₅

theorem upgrade_coordinate (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (ha : A ⊆ V.erase i) (hk : T.K A) :
    disjointAvg (p s) (V.erase i) (fun Y => T.increment s (insert i Y)) A ≤ T.Z s V A := by
  have ha' := ha.trans (erase_subset ..)
  have hiA := notMem_mono ha (notMem_erase i V)
  have hp : Intersects (V \ A) (fun Y => i ∈ Y) :=
    fun _ _ _ _ h₁ h₂ h => disjoint_left.mp h h₁ h₂
  have h := conditional_upgrade hs hu ht.legal ht.nested ha' hk hp
  have he : V \ A = insert i (V.erase i \ A) := by ext; simp; grind
  have hn : i ∉ V.erase i \ A := notMem_mono (sdiff_subset ..) (notMem_erase i V)
  rw [he,bern_insert hn] at h
  rw [Z,le_div_iff₀ (probs hs).1, mul_comm,disjointAvg,← bern_mul]
  apply le_trans _ h
  obtain ⟨hg,_,hgu⟩ := probs hs
  apply bern_le hg.le (by linarith [(probs hs).2.1])
  intro Y hy
  simp only [flag_not _ (notMem_mono hy hn),flag_of _ (mem_insert_self i Y),zero_mul,
    mul_zero,one_mul,zero_add,le_refl]

theorem Down.marked_upgrade (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) (ha : A ⊆ V.erase i) (hk : T.K A) :
    disjointAvg (p s) (V.erase i) (T.sameMid i) A ≤ T.Z s V (insert i A) := by
  obtain ⟨hg,hq,hgu⟩ := probs hs
  rw [hd.Z_diff hs hi ha,le_sub_iff_add_le,add_comm]
  apply le_trans _ (upgrade_coordinate hs hu ht hi ha hk)
  unfold disjointAvg
  rw [← bern_add]
  exact bern_le hg.le (by linarith) fun Y hy => increment_lower hs ht hi hd (hy.trans (sdiff_subset ..))

def weightedScore (T : Table) (s : ℕ) (V : Edge) :=
  pair (p (s+1)) V (fun A => odds s + T.J s A) (T.Z s V)

theorem Down.marked_identity (hs : 3 ≤ s) (hi : i ∈ V) (hd : T.Down V i) :
    let z := p (s+1)
    let C := odds s
    let m := T.beta (s+1) V i + C*T.eta (s+1) V i
    T.weightedScore s V = C*m + pair z (V.erase i)
      (fun A => C+T.J s A-2*z*T.loss C i A) (fun A => T.Z s V (insert i A)) := by
  let W := V.erase i
  let z := p (s+1)
  let g := p s
  let C := odds s
  let J := T.J s
  let N := T.loss C i
  let Z := fun A => T.Z s V (insert i A)
  let L := disjointAvg g W N
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  have h₁ : pair z W J L = -g * pair z W N Z := by
    unfold L
    rw [self_adjoint hz hz' he,pair,pair,← bern_mul]
    apply bern_congr
    intro A _
    have ha := at_one (notMem_erase i V) A J g
    rw [insert_erase hi] at ha
    change _ = -g * (N A * response g V J (insert i A))
    rw [ha]
    change 0 < g at hg
    field_simp
    rfl
  have h₂ : bern z W L = bern z W N := disjoint_mean hz hz' he W N
  have h₃ : (1-z)*bern z W N = T.beta (s+1) V i + C*T.eta (s+1) V i := by
    have hq : 1-z = q (s+1) := by unfold z; linarith [(probs (show 3 ≤ s+1 by omega)).2.2]
    rw [hq]
    unfold N loss beta eta prob W z
    rw [bern_add,bern_mul]; ring
  have h₄ : T.weightedScore s V =
      pair z W (fun A => C+J A-2*z*N A) Z + z*pair z W N Z +
        (1-z)*(C*bern z W L + pair z W J L) := by
    unfold weightedScore pair
    conv_lhs => arg 2; rw [← insert_erase hi]
    rw [bern_insert (notMem_erase i V),← bern_mul z W z,← bern_mul z W C,← bern_add z W,
      ← bern_add z W,← bern_mul z W (1-z),← bern_add]
    apply bern_congr
    intro A ha
    have hJ : J (insert i A)-J A = -N A := hd.tilt_diff (ha.trans (erase_subset ..)) _
    have hZ : Z A = T.Z s V A - L A := hd.Z_diff hs hi ha
    have hJ' : T.J s (insert i A) = J A - N A := by rw [← sub_eq_zero]; unfold J at *; linarith
    dsimp only
    rw [hJ']
    change (1-z)*((C+J A)*T.Z s V A)+z*((C+(J A-N A))*Z A) = _
    rw [show T.Z s V A = Z A + L A by linarith]
    ring
  dsimp only
  rw [h₄,h₁,h₂,← h₃]
  change _ = C*((1-z)*bern z W N)+pair z W (fun A => C+J A-2*z*N A) Z
  change g*(1-z) = z at he
  linear_combination -(pair z W N Z)*he

end Table
end
end FixT
