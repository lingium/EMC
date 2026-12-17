module

public import FixT.Positive

/-! Convert the pointwise lower bound to a bilinear comparison on the
remaining coordinates. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Table
noncomputable section
variable {s i : ℕ} {V A : Edge} {T : Table} {θ : ℝ}

theorem middle_identity (hs : 3 ≤ s) (hi : i ∈ V) (T : Table) (ha : A ⊆ V.erase i) :
    (1-p s)*disjointAvg (p s) (V.erase i) (diff i (T.J s)) A =
      1-disjointAvg (p s) (V.erase i) (T.oneDeficit s i) A + p s*T.Z s V A := by
  have hg := (probs hs).1
  have hh := response_diff hg (notMem_erase i V) ha (T.J s)
  have he := at_one (notMem_erase i V) A (T.J s) (p s)
  rw [insert_erase hi,diff] at hh
  rw [insert_erase hi] at he
  change T.Z s V (insert i A) - T.Z s V A = _ at hh
  change T.Z s V (insert i A) = _ at he
  rw [eq_div_iff hg.ne'] at he
  unfold disjointAvg at hh he ⊢
  unfold diff at hh ⊢
  unfold oneDeficit
  rw [bern_sub] at hh
  rw [bern_sub,bern_sub,bern_one]
  linarith only [he,hh,congrArg (p s * ·) hh]

theorem middle_pair (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) :
    let z := p (s+1)
    let g := p s
    let W := V.erase i
    bern z W T.mid - pair z W (T.oneDeficit s i) (disjointAvg g W T.mid) ≤
      (1-g)*pair z W (diff i (T.J s)) (disjointAvg g W T.mid) := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  dsimp only
  rw [self_adjoint hz hz' he _ (T.oneDeficit s i),self_adjoint hz hz' he _ (diff i (T.J s)),
    pair,pair,← bern_sub,← bern_mul]
  apply bern_le hz.le hz'.le
  intro A ha
  by_cases hb : T.middleRow A
  · rw [show T.mid A = 1 from flag_of _ hb,one_mul,one_mul,middle_identity hs hi T ha]
    exact le_add_of_nonneg_right (mul_nonneg hg.le (z_nonneg hs hu ht.legal ht.nested
      (ha.trans (erase_subset ..)) hb.1))
  rw [show T.mid A = 0 from flag_not _ hb,zero_mul,zero_mul,sub_zero,mul_zero]

theorem Up.rate_compare (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Up V i) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    let z := p (s+1)
    let W := V.erase i
    0 ≤ T.rate s V θ i ∧
      q (s+1)*(bern z W T.mid - pair z W (T.majorant s i θ) (disjointAvg (p s) W T.mid)) ≤
        T.rate s V θ i := by
  let W := V.erase i
  let D := diff i (T.J s)
  let M := disjointAvg (p s) W T.mid
  let Z := fun A => T.Z s V (insert i A)
  let z := p (s+1)
  let u := 1-p s
  let H := fun A => (D A+θ*diff i T.mid A)*Z A + θ*(D A*M A)
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  have hq := (probs (by omega : 3 ≤ s+1)).2.1
  have hu' : 0 ≤ u := sub_nonneg.mpr hg'
  have h₀ : T.rate s V θ i = u*q (s+1)*bern z W H := by
    rw [weighted_derivative hs hi]
    unfold H
    rw [bern_add,bern_mul]
    rfl
  have hp : 0 ≤ bern z W H := (bern_const ..).ge.trans
    (bern_le hz.le hz'.le fun _ ha => (hd.positive_point hs hu ht hi hθ hθ' ha).1)
  dsimp only
  rw [h₀]
  refine ⟨by positivity,?_⟩
  have h₁ : pair z W D M - (1-θ)*odds s*pair z W (T.oneMid i) M ≤ bern z W H := by
    rw [pair,pair,← bern_mul,← bern_sub]
    apply bern_le hz.le hz'.le
    intro A ha
    rw [← mul_assoc _ (T.oneMid i A),← sub_mul]
    exact (hd.positive_point hs hu ht hi hθ hθ' ha).2
  have h₂ : pair z W (T.majorant s i θ) M =
      pair z W (T.oneDeficit s i) M + (1-θ)*u*odds s*pair z W (T.oneMid i) M := by
    simp only [pair,majorant,add_mul,mul_assoc,bern_add,bern_mul,u]
  have h₃ : bern z W T.mid - pair z W (T.oneDeficit s i) M ≤ u*pair z W D M :=
    middle_pair hs hu ht hi
  rw [h₂,mul_comm u, mul_assoc (q (s+1)) u]
  apply mul_le_mul_of_nonneg_left _ hq.le
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hu']

end
end FixT.Table
