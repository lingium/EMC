module

public import FixT.HeavyWitness
public import FixT.HeavyCoord
public import FixT.HeavyField

/-! A single loss variable on the smaller cube. When s = 3 the stable
middle event is retained in the zero-section estimate. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge Filter Topology FixT.Cube
namespace FixT.Heavy
noncomputable section

variable {s i : ℕ} {V A : Edge} {T : Table}

def reduced (s : ℕ) (T : Table) (i : ℕ) (A : Edge) :=
  T.loss (odds s) i A + if s = 3 then T.sameMid i A else 0

def sectionMean (s : ℕ) (a β η : ℝ) :=
  (1+p s)*(β+odds s*η) + if s = 3 then a-η-p s*β else 0

def center (s : ℕ) (μ : ℝ) :=
  q (s+1)/4 + midpoint (p s) - (1+midpoint (p s))*μ

def square (s : ℕ) (μ η : ℝ) :=
  width (p s)^2*(μ-μ^2+(odds s-1)*((1+p s)*odds s*η))

def defect (s : ℕ) (T : Table) (V : Edge) (A : Edge) :=
  flag (T.K A)*max 0 (1/4-T.Z s V A)

theorem reduced_point (ht : Standard (s+1) V T) (hi : i ∈ V)
    (ha : A ⊆ V.erase i) :
    reduced s T i A * reduced s T i A =
      reduced s T i A + (odds s-1)*odds s*T.dies i A := by
  by_cases hb : T.dropLow i A
  · have hn : ¬ T.dropHigh i A := fun h => hb.2 (ht.extend _ (ha.trans (erase_subset ..)) i hi h.1)
    have hh : ¬ (T.middleRow A ∧ T.middleRow (insert i A)) := fun h => hb.2 h.2.1
    simp [reduced,Table.loss,Table.sameMid,Table.dies,flag,hb,hn,hh]
    ring
  by_cases hc : T.dropHigh i A
  · have hh : ¬ (T.middleRow A ∧ T.middleRow (insert i A)) := fun h => h.1.2 hc.1
    simp [reduced,Table.loss,Table.sameMid,Table.dies,flag,hb,hc,hh]
  simp [reduced,Table.loss,Table.sameMid,Table.dies,flag,hb,hc]
  split <;> simp

theorem reduced_mean (hs : 3 ≤ s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Down V i) :
    bern (p (s+1)) (V.erase i) (reduced s T i) =
      sectionMean s (prob (s+1) V T.middleRow) (T.beta (s+1) V i) (T.eta (s+1) V i) := by
  have hL : bern (p (s+1)) (V.erase i) (T.loss (odds s) i) =
      (1+p s)*(T.beta (s+1) V i+odds s*T.eta (s+1) V i) := by
    change bern _ _ (fun A => T.falls i A+odds s*T.dies i A) = _
    rw [bern_add,bern_mul,Table.falls_mean hs,Table.dies_mean hs]
    ring
  unfold reduced sectionMean
  rw [bern_add,hL]
  split
  · simp only [hd.same_mean hs ht hi]
  · simp_all only [bern_const]

theorem reduced_square (hs : 3 ≤ s) (ht : Standard (s+1) V T) (hi : i ∈ V) :
    let z := p (s+1)
    let W := V.erase i
    let F := reduced s T i
    let R := remainder z (p s) W F
    pair z W R R ≤ square s (bern z W F) (T.eta (s+1) V i) := by
  intro z W F R
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  have h : pair z W F F = bern z W F + (odds s-1)*odds s*((1+p s)*T.eta (s+1) V i) := by
    rw [← Table.dies_mean hs,← bern_mul,← bern_add]
    exact bern_congr (fun _ ha => reduced_point ht hi ha)
  apply (remainder_sq hz hz' he hg.le hg' W F).trans_eq
  rw [Cube.variance,h,square]
  ring

theorem upgrade_reduced (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) (ha : A ⊆ V.erase i) (hk : T.K A) :
    disjointAvg (p s) (V.erase i) (reduced s T i) A ≤ T.Z s V A ∧
      reduced s T i A = T.falls i A := by
  constructor
  · apply le_trans _ (Table.upgrade_coordinate hs hu ht hi ha hk)
    apply bern_le (probs hs).1.le (conditional_bias hs).2.2.2.2
    intro B hb
    apply le_trans _ (Table.increment_lower hs ht hi hd (hb.trans (sdiff_subset ..)))
    apply add_le_add le_rfl
    split
    · exact le_rfl
    exact flag_nonneg _
  have hn : ¬ T.dropLow i A := fun h => h.2 (ht.extend _ (ha.trans (erase_subset ..)) i hi hk)
  have hh : ¬ (T.middleRow A ∧ T.middleRow (insert i A)) := fun h => h.1.2 hk
  simp [reduced,Table.loss,Table.falls,Table.sameMid,flag,hn,hh]

theorem midpoint_ge (hs : 3 ≤ s) : p (s+1)/4 ≤ midpoint (p s) := by
  have hg : p s ≤ 1/3 := (regular hs).g₁
  unfold Cube.midpoint
  nlinarith [(probs hs).1,(conditional_bias hs).1,(p_mul hs)]

theorem section_zero (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (hd : T.Down V i) (ha : A ⊆ V.erase i) :
    let z := p (s+1)
    let W := V.erase i
    let F := reduced s T i
    let R := remainder z (p s) W F
    defect s T V A ≤ max 0 (center s (bern z W F)-R A) + z/4*T.falls i A := by
  intro z W F R
  have hp : 0 < z := (conditional_bias hs).1
  have h₀ : 0 ≤ T.falls i A := flag_nonneg _
  have h₁ : T.falls i A ≤ 1 := by unfold Table.falls flag;split <;> norm_num
  have h₂ : 0 ≤ z/4*T.falls i A := by positivity
  unfold defect
  by_cases hk : T.K A
  · rw [flag_of _ hk,one_mul]
    obtain ⟨hz,he⟩ := upgrade_reduced hs hu ht hi hd ha hk
    have hx : center s (bern z W F)-R A = q (s+1)/4+midpoint (p s)-
        disjointAvg (p s) W F A-midpoint (p s)*T.falls i A := by
      unfold R center remainder
      rw [show F A = _ from he]
      ring
    refine max_le (add_nonneg (le_max_left ..) h₂) (le_trans ?_
      (add_le_add (le_max_right ..) le_rfl))
    rw [hx]
    change disjointAvg (p s) W F A ≤ _ at hz
    unfold z
    linarith only [hz,mul_nonneg (sub_nonneg.mpr (midpoint_ge hs)) (sub_nonneg.mpr h₁),
      (probs (by omega : 3 ≤ s+1)).2.2]
  rw [flag_not _ hk,zero_mul]
  exact add_nonneg (le_max_left ..) h₂

theorem section_one (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) (hi : i ∈ V)
    (ha : A ⊆ V.erase i) :
    defect s T V (insert i A) ≤ 1/4*T.keep i A := by
  have ha' := insert_subset hi (ha.trans (erase_subset ..))
  unfold defect Table.keep
  by_cases hk : T.K (insert i A)
  · rw [flag_of _ hk,one_mul,mul_one]
    have hz := z_nonneg hs hu ht.legal ht.nested ha' (ht.nested _ ha' hk)
    exact max_le (by norm_num) (sub_le_self _ hz)
  simp [flag,hk]

end
end FixT.Heavy
