module

public import FixT.HeavyCoordScalar

/-! Keeping the middle-to-top transition in the conditional derivative. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube
namespace FixT.Heavy
noncomputable section

variable {s i : ℕ} {V A : Edge} {T : Table}

theorem indicator_lower (hs : 3 ≤ s) (V : Edge) (f : Edge → ℝ)
    (hf : ∀ A ⊆ V, f A*f A = f A) :
    let z := p (s+1)
    let g := p s
    let q₀ := q (s+1)
    let e := q₀*bern z V f
    e*((1+g)^2*e-g) ≤ q₀*pair z V f (disjointAvg g V f) := by
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  have h := gap_square hz hz' he hg.le hg' V f f (1/2)
  unfold gapForm variance at h
  rw [show pair (p (s+1)) V f f = bern (p (s+1)) V f from bern_congr hf] at h
  have hq := (probs (by omega : 3 ≤ s+1)).2.1
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left h hq.le,
    congrArg (fun a => (1+p s)*q (s+1)*bern (p (s+1)) V f^2*a) (bias_inverse hs)]

def rise (T : Table) (i : ℕ) (A : Edge) := flag (T.middleRow A ∧ T.K (insert i A))
def riseMean (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  q (s+1)*bern (p (s+1)) (V.erase i) (rise T i)

theorem rise_point (hs : 3 ≤ s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Up V i) (ha : A ⊆ V.erase i) :
    -diff i T.mid A ≤ rise T i A ∧ rise T i A ≤ diff i (T.J s) A ∧
      rise T i A ≤ T.mid A := by
  have hv := ha.trans (erase_subset ..)
  obtain ⟨hb,hk⟩ := hd A hv
  have hn := ht.nested A hv
  have hn' := ht.nested _ (insert_subset hi hv)
  have hc := (odds_pos hs).le
  by_cases hh : T.K (insert i A)
  · by_cases hi : T.K A
    · simp [diff,Table.J,Table.zero,Table.mid,Table.middleRow,rise,flag,hh,hi,hn hi,hn' hh]
    by_cases hj : T.B A
    · simp [diff,Table.J,Table.zero,Table.mid,Table.middleRow,rise,flag,hh,hi,hj,hn' hh]
    simp [diff,Table.J,Table.zero,Table.mid,Table.middleRow,rise,flag,hh,hi,hj,hn' hh]
    linarith
  have hi := mt hk hh
  by_cases hj : T.B A
  · simp [diff,Table.J,Table.zero,Table.mid,Table.middleRow,rise,flag,hh,hi,hj,hb hj]
  by_cases hu : T.B (insert i A) <;>
    simp [diff,Table.J,Table.zero,Table.mid,Table.middleRow,rise,flag,hh,hi,hj,hu,hc]

theorem rise_bounds (hs : 3 ≤ s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Up V i) :
    prob (s+1) V T.middleRow-T.midOne s V i ≤ riseMean T s V i ∧
      riseMean T s V i ≤ T.w s V i := by
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  have hh : T.midOne s V i = prob (s+1) V T.middleRow + T.midSlope s V i :=
    Table.section_mean hi _ _
  have hp : q (s+1) = 1-p (s+1) := by linarith [(probs (by omega : 3 ≤ s+1)).2.2]
  have hq := sub_nonneg.mpr hz'.le
  rw [hh,sub_add_cancel_left,riseMean,hp,Table.midSlope,Table.w,Cube.slope,Cube.slope,
    ← mul_neg,← neg_one_mul (bern _ _ (diff i T.mid)),← bern_mul]
  exact ⟨mul_le_mul_of_nonneg_left (bern_le hz.le hz'.le
      fun _ ha => by rw [neg_one_mul];exact (rise_point hs ht hi hd ha).1) hq,
    mul_le_mul_of_nonneg_left (bern_le hz.le hz'.le
      fun _ ha => (rise_point hs ht hi hd ha).2.1) hq⟩

theorem rise_floor (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Up V i) :
    (1-p s)*riseMean T s V i*((1+p s)^2*riseMean T s V i-p s) ≤ T.rate s V 1 i := by
  obtain ⟨hz,hz',_,hg,hg'⟩ := conditional_bias hs
  let W := V.erase i
  let D := diff i (T.J s)
  let M := disjointAvg (p s) W T.mid
  let Z := fun A => T.Z s V (insert i A)
  let z := p (s+1)
  let u := 1-p s
  let E := rise T i
  let H := fun A => (D A+1*diff i T.mid A)*Z A + 1*(D A*M A)
  have hq := (probs (by omega : 3 ≤ s+1)).2.1
  have hu' : 0 ≤ u := sub_nonneg.mpr hg'
  have h₀ : T.rate s V 1 i = u*q (s+1)*bern z W H := by
    rw [Table.weighted_derivative hs hi]
    unfold H
    rw [bern_add,bern_mul]
    rfl
  have h₁ : pair z W E (disjointAvg (p s) W E) ≤ bern z W H := by
    refine bern_le hz.le hz'.le fun A ha => ?_
    have hm : disjointAvg (p s) W E A ≤ M A := by
      apply bern_le hg.le hg'
      intro B hb
      exact (rise_point hs ht hi hd (hb.trans (sdiff_subset ..))).2.2
    have hm' : 0 ≤ M A := (bern_const ..).ge.trans
      (bern_le hg.le hg' fun _ _ => flag_nonneg _)
    have hh : D A*M A ≤ H A := by
      have hh := (hd.positive_point hs hu ht hi zero_le_one le_rfl ha).2
      simpa only [sub_self,zero_mul,sub_zero] using hh
    exact ((mul_le_mul_of_nonneg_left hm (show 0 ≤ E A from flag_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (rise_point hs ht hi hd ha).2.1 hm')).trans hh
  have h₂ := indicator_lower hs W E (fun A _ => by simp [E,rise,flag])
  rw [h₀,mul_assoc u,mul_assoc u]
  exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₁ hq.le)) hu'


theorem rise_cost (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Up V i) :
    let W := input s
    W.cost (1-T.meanJ s V-T.w s V i) (prob (s+1) V T.middleRow) (T.midOne s V i) ≤
      W.Q*T.rate s V 1 i := by
  intro W
  have hg : 0 < W.g := (probs hs).1
  have hq := (regular hs).Q
  have hh := (hd.positive_rate hs hu ht hi (θ := 1) zero_le_one le_rfl
    (ξ := W.ξ) (Δ := W.Δ) (by unfold Data.ξ;linarith) (by unfold Data.Δ;positivity)
    (by change W.g^2*W.Q ≤ _;unfold Data.ξ Data.Δ;exact le_of_eq (by ring))).2
  rw [show rateFactor s 1 = 1 by simp [rateFactor]] at hh
  have hq' : W.Q*p (s+1) = W.g := p_mul hs
  have he : W.A = 1+Cube.midpoint (p s) := rfl
  rw [Data.cost,he,← hq']
  change _ ≤ W.Q * _
  unfold Table.deficit at hh
  unfold Table.w
  change (W.ξ-(1+Cube.midpoint (p s))*(1-T.meanJ s V-_) )*
    (W.Q*prob (s+1) V T.middleRow-W.Q*p (s+1)*T.midOne s V i) -
    W.Δ*W.Q*((1-T.meanJ s V-_)*(1+odds s)-odds s*T.midOne s V i) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh hq.le]

namespace Data
variable {W : Data}

structure Above (W : Data) (v w u a b : ℝ) : Prop where
  basic : v ≤ W.kP+W.L*w+W.sM
  first : w*(v-W.kP-W.L*w) ≤ W.sM*W.cap (a-b)
  second : W.Q*(w*(v-W.kP-W.L*w)-W.sM*(a-b))+W.lam*W.cost (u-w) a b ≤ 0

theorem above_of_item (h : W.Regular) (H : W.Checked) {a b u v w l e : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1)
    (hv : v ≤ W.params.perWeight 1 0 w (l/w) ((b-a)/w))
    (he : a-b ≤ e) (he' : e ≤ w) (hl : 0 ≤ l)
    (h₁ : W.u*e*(W.Q^2*e-W.g) ≤ l) (h₂ : W.cost (u-w) a b ≤ W.Q*l) :
    W.Above v w u a b := by
  have hm := H.sM
  have hL := H.lam
  have hid : W.params.perWeight 1 0 w (l/w) ((b-a)/w) =
      W.up w + (W.sM*(a-b)-W.lam*l)/w := by
    simp only [params,Quartic.Params.perWeight,up,Data.u,Q,b₂]
    ring
  rw [hid] at hv
  have hb : w*(v-W.kP-W.L*w) ≤ W.sM*(a-b)-W.lam*l := by
    rw [mul_comm,← le_div_iff₀ hw]
    linarith only [hv,up_bound h hw.le hw']
  refine ⟨?_,hb.trans (cap_bound h H he hl h₁),?_⟩
  · apply le_of_mul_le_mul_left _ hw
    linarith only [hb,mul_nonneg hL.le hl,mul_le_mul_of_nonneg_left (he.trans he') hm.le]
  linarith only [mul_le_mul_of_nonneg_left hb h.Q.le,mul_le_mul_of_nonneg_left h₂ hL.le]

end Data

theorem pos_at (hs : 3 ≤ s) (hu : Upper s) (H : (input s).Checked)
    (ht : Standard (s+1) V T) (hi : i ∈ V) (hw : 0 < T.w s V i)
    (hm : 0 ≤ T.meanJ s V) {v : ℝ}
    (hv : v ≤ (input s).params.item s V T 1 0 i) :
    (input s).Above v (T.w s V i) (1-T.meanJ s V)
      (prob (s+1) V T.middleRow) (T.midOne s V i) := by
  have hd := mixed_indices hs ht hi hw
  have hb : 0 ≤ T.deficit s V i := (Table.midOne_bounds hs ht hi).1.trans (Table.midOne_bounds hs ht hi).2
  have hw' : T.w s V i ≤ 1 := (sub_nonneg.mp hb).trans (sub_le_self _ hm)
  have he : T.midOne s V i = prob (s+1) V T.middleRow + T.midSlope s V i :=
    Table.section_mean hi _ _
  rw [Quartic.Params.item,Table.gamma,Table.midRatio,← sub_eq_of_eq_add' he] at hv
  exact Data.above_of_item (regular hs) H hw hw' hv (rise_bounds hs ht hi hd).1
    (rise_bounds hs ht hi hd).2 (hd.rate_compare hs hu ht hi zero_le_one le_rfl).1
    (rise_floor hs hu ht hi hd) (rise_cost hs hu ht hi hd)

end
end FixT.Heavy
