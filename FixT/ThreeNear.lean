module

public import FixT.ThreeLinear

/-! Quantitative consequences of near equality and small middle mass. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

structure Near (r : ℝ) (V : Edge) (T : Table) : Prop extends Standard 3 V T where
  pos : 0 < r
  small : r ≤ 1/1000
  value : 5/9 - r^2/1000000 ≤ T.value 3 V
  middle : prob 3 V T.B - prob 3 V T.K ≤ r^2/1000000

def massB (V : Edge) (T : Table) := bern (p 3) V (indB T)
def massQ (V : Edge) (T : Table) := avg V (indQ T)
def linB (V : Edge) (T : Table) (i : ℕ) := cb V T {i}
def firstWt (V : Edge) (T : Table) := ∑ i ∈ V, linB V T i ^ 2
def secondWt (V : Edge) (T : Table) := ∑ S ∈ V.powersetCard 2, cb V T S ^ 2
def higher (V : Edge) := V.powerset.filter fun S => 3 ≤ #S

variable {r : ℝ} {V S : Edge} {T : Table}

theorem Near.gap (h : Near r V T) :
    ∑ S ∈ V.powerset.erase ∅, modeError V T S ≤ r^2 := by
  linarith only [total_gap h.toStandard,h.value,sq_nonneg r]

theorem Near.tiny (h : Near r V T) : r^2 ≤ r := by nlinarith [h.pos,h.small]

theorem Near.mass_bounds (h : Near r V T) :
    |massB V T - 5/9| ≤ r ∧ |massQ V T - 2/9| ≤ 3*r := by
  let π := law V T
  have he : Estimate π (energy V T) := estimate h.toStandard
  have hσ := he.toProbability.scaled
  have hs : 5/9 - r^2/1000000 ≤ score π := by rw [show score π = _ from actual_score h.toStandard]; exact h.value
  obtain ⟨hB,hK,_⟩ := law_moments h.legal h.nested
  have hm : meanB π - meanK π ≤ r^2/1000000 := by rw [show π = _ from rfl,hB,hK]; exact h.middle
  have ho : off π ≤ r := by
    have hh : (off π)^2 ≤ r^2 := by
      linarith only [hσ,hs,he.deficit,he.nonneg,sq_nonneg (sigma π),
        mul_nonneg (he.nn .s002) (he.nn .s111),sq_nonneg r]
    exact (le_abs_self _).trans ((sq_le_sq.mp hh).trans_eq (abs_of_pos h.pos))
  have hh : total π = 1 := he.norm
  have hs' := he.score_le
  have hc : massB V T = meanB π := hB.symm
  have hq : massQ V T = meanQ π := (empty_moments h.toStandard).2.2.1
  rw [hc,hq]
  unfold score meanB meanK at hs hm hs'
  unfold off at ho
  unfold total at hh
  unfold meanB meanQ
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith only [hh,hs,h.tiny,h.pos,he.nn .s001,he.nn .s011,he.nn .s012,he.nn .s111],
    by linarith only [hs',hm,h.tiny,h.pos]⟩,
    ⟨by linarith only [hh,hs,ho,h.tiny,h.pos,he.nn .s000,he.nn .s001,he.nn .s011,
      he.nn .s012,he.nn .s111],
    by linarith only [hh,hs',hm,ho,h.tiny,h.pos,he.nn .s000,he.nn .s001,he.nn .s011,
      he.nn .s012,he.nn .s111]⟩⟩

theorem sum_degrees (V : Edge) (f : Edge → ℝ) :
    ∑ S ∈ V.powerset, f S = f ∅ + (∑ i ∈ V, f {i}) +
      (∑ S ∈ V.powersetCard 2, f S) + ∑ S ∈ higher V, f S := by
  let I := V.powerset.erase ∅
  have h₁ : I.filter (fun S => #S = 1) = V.image singleton := by
    ext S
    simp only [I,mem_filter,mem_erase,mem_powerset,mem_image]
    constructor
    · rintro ⟨⟨_,hs⟩,he⟩
      obtain ⟨i,rfl⟩ := card_eq_one.mp he
      exact ⟨i,singleton_subset_iff.mp hs,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      simp [hi]
  let J := I.filter fun S => ¬#S = 1
  have h₂ : J.filter (fun S => #S = 2) = V.powersetCard 2 := by
    ext S
    simp only [I,J,mem_filter,mem_erase,mem_powerset,mem_powersetCard]
    grind [card_eq_zero]
  have h₃ : J.filter (fun S => ¬#S = 2) = higher V := by
    ext S
    simp only [I,J,higher,mem_filter,mem_erase,mem_powerset]
    grind [card_eq_zero]
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset V)),
    ← sum_filter_add_sum_filter_not I (fun S => #S = 1),h₁,
    ← sum_filter_add_sum_filter_not J (fun S => #S = 2),h₂,h₃,
    sum_image (by intro i _ j _ h; exact singleton_injective h)]
  ring

theorem Near.tail (h : Near r V T) : ∑ S ∈ higher V, cb V T S ^ 2 ≤ r^2 := by
  have hsub : higher V ⊆ V.powerset.erase ∅ := by
    intro S hs
    obtain ⟨hS,hc⟩ := mem_filter.mp hs
    exact mem_erase.mpr ⟨by rintro rfl; simp at hc,hS⟩
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f := modeError V T) hsub (fun _ _ _ => penalty_nonneg ..)).trans h.gap)
  apply sum_le_sum
  intro S hs
  have hh : 3 ≤ #S := (mem_filter.mp hs).2
  rw [modeError,penalty,ite_eq_right (by omega : #S ≠ 1),ite_eq_right (by omega : #S ≠ 2),sizeSq]
  linarith only [sq_nonneg (ck V T S), sq_nonneg (cq V T S), sq_nonneg (cp V T S)]

theorem Near.weights (h : Near r V T) :
    |firstWt V T - 16/81| ≤ 16*r ∧ |secondWt V T - 4/81| ≤ 20*r := by
  let μ := massB V T
  let W := firstWt V T
  let Z := secondWt V T
  let tail := ∑ S ∈ higher V, cb V T S ^ 2
  let rem := ∑ S ∈ higher V, corr #S * cb V T S ^ 2
  have ht : 0 ≤ tail := sum_nonneg fun _ _ => sq_nonneg _
  have htt : tail ≤ r := h.tail.trans h.tiny
  have hr : |rem| ≤ r := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ htt
    refine sum_le_sum fun S hs => ?_
    have hc := corr_high (show 3 ≤ #S from (mem_filter.mp hs).2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg (cb V T S))]
    exact mul_le_of_le_one_left (sq_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hmean : cb V T ∅ = μ := coeff_empty ..
  have h₁ : μ = μ^2 + W + Z + tail := by
    have he : pair (p 3) V (indB T) (indB T) = μ := by
      apply bern_congr
      intro A _
      by_cases hb : T.B A <;> simp [indB,flag,hb]
    rw [parseval bias_pos bias_lt] at he
    change ∑ S ∈ V.powerset, cb V T S * cb V T S = μ at he
    simp only [← sq] at he
    rw [sum_degrees,hmean] at he
    exact he.symm
  have h₂ : massQ V T = μ^2 + (-1/2)*W + (1/4)*Z + rem := by
    have hh : massQ V T = pair (p 3) V (indB T) (disjointAvg (1/2) V (indB T)) :=
      (empty_moments h.toStandard).2.2.1.trans (law_moments h.legal h.nested).2.2.1
    rw [hh,disjoint_sum,sum_degrees]
    have he (S : Edge) : corr #S * coeff (p 3) V (indB T) S * coeff (p 3) V (indB T) S =
        corr #S * cb V T S ^ 2 := by unfold cb; ring
    simp_rw [he]
    have hf : ∑ S ∈ V.powersetCard 2, corr #S * cb V T S ^ 2 = (1/4)*Z := by
      unfold Z secondWt
      rw [mul_sum]
      exact sum_congr rfl fun S hs => by rw [(mem_powersetCard.mp hs).2]; norm_num [corr]
    rw [hf,hmean]
    have hg : ∑ i ∈ V, corr #({i}:Edge) * cb V T {i} ^ 2 = (-1/2)*W := by
      simp only [W,firstWt,linB,mul_sum,card_singleton,corr,pow_one]
    rw [hg,card_empty,show corr 0 = 1 by norm_num [corr],one_mul]
  have hm : |μ - 5/9| ≤ r := h.mass_bounds.1
  have hm' : |μ^2 - (5/9)^2| ≤ 2*r := by
    rw [sq_sub_sq,abs_mul]
    have hh : |μ + 5/9| ≤ 2 := abs_le.mpr ⟨by linarith [abs_le.mp hm,h.small],
      by linarith [abs_le.mp hm,h.small]⟩
    exact mul_le_mul hh hm (abs_nonneg _) (by norm_num)
  change |W - 16/81| ≤ 16*r ∧ |Z - 4/81| ≤ 20*r
  rw [abs_le,abs_le]
  constructor <;> constructor <;>
    linarith only [h₁,h₂,ht,htt,abs_le.mp hr,abs_le.mp hm,abs_le.mp hm',abs_le.mp h.mass_bounds.2]

end
end FixT.Three
