module

public import FixT.Merge
public import FixT.Upgrade

/-! Optimization takes place in one finite dimension at a time. The global
supremum is used only to compare tables on different finite grounds. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

variable {t : ℕ} {T : Table} {V : Edge} {c : ℝ}

def ratio (t : ℕ) (V : Edge) (T : Table) := prob t V T.K / prob t V T.zero

def ratios (t : ℕ) (V : Edge) : Set ℝ :=
  {r | ∃ T, Standard t V T ∧ 0 < prob t V T.zero ∧ ratio t V T = r}

def allRatios (t : ℕ) := ⋃ V : Edge, ratios t V

def bestRatio (t : ℕ) := sSup (allRatios t)

theorem finite_probs (t : ℕ) (V : Edge) :
    (Set.range (prob t V)).Finite := by
  classical
  let w := fun G : Family => prob t V (fun A => A ∈ G)
  apply (V.powerset.powerset.finite_toSet.image w).subset
  rintro _ ⟨P,rfl⟩
  refine ⟨V.powerset.filter P,mem_powerset.mpr (filter_subset ..),?_⟩
  exact bern_congr fun A ha => by simp [mem_powerset.mpr ha]

theorem finite_ratios (t : ℕ) (V : Edge) : (ratios t V).Finite := by
  have hf := finite_probs t V
  apply ((hf.prod hf).image (fun y => y.1/y.2)).subset
  rintro _ ⟨T,_,_,rfl⟩
  exact ⟨(prob t V T.K,prob t V T.zero),⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,rfl⟩

theorem ratio_upper (ht : 3 ≤ t) (h : Standard t V T) :
    prob t V T.K ≤ ((t-1:ℕ) : ℝ) * prob t V T.zero := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact h.legal.ratio_upper ht h.nested

theorem ratios_bounded (ht : 3 ≤ t) : BddAbove (allRatios t) := by
  refine ⟨((t-1:ℕ) : ℝ),?_⟩
  intro r hr
  obtain ⟨W,T,h,hp,rfl⟩ := Set.mem_iUnion.mp hr
  exact (div_le_iff₀ hp).mpr (ratio_upper ht h)

theorem tilt_bound (ht : 3 ≤ t) (h : Standard t V T)
    (hc : ∀ r ∈ ratios t V, r ≤ c) :
    bern (p t) V (T.tilt c) ≤ 0 := by
  rw [tilt_mean,← Table.zero_mass,sub_nonpos]
  rcases (prob_bounds ht V T.zero).1.eq_or_lt with he | hp
  · have hu := ratio_upper ht h
    rw [← he,mul_zero] at hu ⊢
    exact hu
  exact (div_le_iff₀ hp).mp (hc _ ⟨T,h,hp,rfl⟩)

theorem best_bound (ht : 3 ≤ t) (h : T.Legal V t) (hn : Below V T.K T.B)
    (hc : 0 ≤ bestRatio t) : bern (p t) V (T.tilt (bestRatio t)) ≤ 0 := by
  obtain ⟨W,U,hs,hk,hb⟩ := standardize h hn
  have hh := tilt_bound ht hs (c := bestRatio t)
    (fun _ hr => le_csSup (ratios_bounded ht) (Set.mem_iUnion.mpr ⟨W,hr⟩))
  rw [tilt_mean,hk,hb] at hh
  rw [tilt_mean]
  exact le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (prob_mono ht (P := T.B) (Q := T.hull.B) fun _ _ hb => .inl hb)) hc)) hh

theorem odds_gt_one (ht : 3 ≤ t) : 1 < odds t := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  obtain ⟨hl,hu⟩ := phase_bounds ht
  rw [odds,lt_div_iff₀ (by linarith : 0 < 1-x t)]
  linarith

theorem ratio_of_failure (ht : 3 ≤ t) (h : ¬ Upper t) :
    ∃ r ∈ allRatios t, odds t < r := by
  have hh : ¬ ∀ V T, Standard t V T → T.value t V ≤ x t :=
    fun h' => h (upper_of_standard ht h')
  push Not at hh
  obtain ⟨V,T,hs,hv⟩ := hh
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hx : 0 < 1-x t := by linarith [(phase_bounds ht).2]
  have hpos : odds t * prob t V T.zero < prob t V T.K := by
    rw [Table.zero_mass,odds,div_mul_eq_mul_div,div_lt_iff₀ hx]
    unfold Table.value at hv
    linarith
  have hd : 0 < prob t V T.zero := by
    refine (prob_bounds ht V T.zero).1.lt_of_ne ?_
    intro he
    have hl := ratio_upper ht hs
    rw [← he,mul_zero] at hl hpos
    exact hpos.not_ge hl
  exact ⟨ratio t V T,Set.mem_iUnion.mpr ⟨V,T,hs,hd,rfl⟩,(lt_div_iff₀ hd).mpr hpos⟩

structure Optimum (t : ℕ) (V : Edge) (T : Table) : Prop extends Standard t V T where
  positive : 0 < prob t V T.zero
  maximal : ∀ r ∈ ratios t V, r ≤ ratio t V T

theorem Optimum.optimal (ht : 3 ≤ t) (ho : Optimum t V T) (U : Table) (hu : Standard t V U) :
    bern (p t) V (U.tilt (ratio t V T)) ≤ bern (p t) V (T.tilt (ratio t V T)) := by
  refine (tilt_bound ht hu ho.maximal).trans_eq ?_
  rw [tilt_mean,← Table.zero_mass,ratio,div_mul_cancel₀ _ ho.positive.ne',sub_self]

theorem Optimum.merge (ht : 3 ≤ t) (ho : Optimum t V T)
    {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j) (hu : T.Up V i) :
    Cube.coeff (p t) V (T.tilt (ratio t V T)) {i,j} ≤ 0 :=
  merge_nonpos ht ho.toStandard (ho.optimal ht) hi hj hne hu

theorem near_optimum (ht : 3 ≤ t) (h : ¬ Upper t) (ε : ℝ) (hε : 0 < ε) :
    ∃ V T, Optimum t V T ∧ odds t < ratio t V T ∧
      bestRatio t - ε < ratio t V T ∧ ratio t V T ≤ bestRatio t := by
  obtain ⟨r,hr,hr'⟩ := ratio_of_failure ht h
  have hlt : odds t < bestRatio t := hr'.trans_le (le_csSup (ratios_bounded ht) hr)
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_lt_csSup (show (allRatios t).Nonempty from ⟨r,hr⟩)
    (show max (odds t) (bestRatio t - ε) < sSup (allRatios t) from
      max_lt hlt (sub_lt_self _ hε))
  obtain ⟨V,hV⟩ := Set.mem_iUnion.mp ha
  obtain ⟨b,hb,hmax⟩ := (finite_ratios t V).toFinset.exists_max_image id
    ⟨a, (finite_ratios t V).mem_toFinset.mpr hV⟩
  simp only [Set.Finite.mem_toFinset,id_eq] at hb hmax
  have h₁ : odds t < b := (lt_of_le_of_lt (le_max_left ..) ha').trans_le (hmax a hV)
  have h₂ := le_csSup (ratios_bounded ht) (Set.mem_iUnion.mpr ⟨V,hb⟩)
  obtain ⟨T,hs,hp,rfl⟩ := hb
  exact ⟨V,T,⟨hs,hp,hmax⟩,h₁,(lt_of_le_of_lt (le_max_right ..) ha').trans_le (hmax a hV),h₂⟩

end
end FixT
