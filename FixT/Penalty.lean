module

public import FixT.Distance

/-! Finite penalized maximization. It is enough to optimize separately
on each ground with the original directions fixed. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {V : Edge} {t i j : ℕ} {T U : Table} {r : ℝ}

def Table.objective (T : Table) (t : ℕ) (V : Edge) (r : ℝ) (U : Table) :=
  bern (p t) V (U.tilt (odds t)) - r*T.dist t V U

theorem dist_self (T : Table) (t : ℕ) (V : Edge) : T.dist t V T = 0 := by
  simp [Table.dist,distance,bern_const]

theorem dist_tri (ht : 3 ≤ t) (V : Edge) (T U R : Table) :
    T.dist t V R ≤ T.dist t V U + U.dist t V R := by
  unfold Table.dist
  linarith only [distance_tri ht V T.B U.B R.B,distance_tri ht V T.K U.K R.K]

theorem finite_objective (T : Table) (V : Edge) (t : ℕ) (r : ℝ) :
    (Set.range (T.objective t V r)).Finite := by
  classical
  let S := V.powerset.powerset
  let tab (p : Family × Family) : Table := ⟨fun X => X ∈ p.1,fun X => X ∈ p.2⟩
  refine ((S.finite_toSet.prod S.finite_toSet).image (T.objective t V r ∘ tab)).subset ?_
  rintro _ ⟨U,rfl⟩
  let L := V.powerset.filter U.B
  let K := V.powerset.filter U.K
  refine ⟨(L,K),⟨mem_powerset.mpr (filter_subset ..),mem_powerset.mpr (filter_subset ..)⟩,?_⟩
  have hB (X) (hx : X ⊆ V) : (tab (L,K)).B X = U.B X := by simp [tab,L,hx]
  have hK (X) (hx : X ⊆ V) : (tab (L,K)).K X = U.K X := by simp [tab,K,hx]
  simp only [Function.comp_apply, Table.objective,Table.dist,distance]
  congr 1
  · exact bern_congr fun X hx => by rw [Table.tilt,Table.tilt,Table.zero,Table.zero,hB X hx,hK X hx]
  · congr 1
    exact congrArg₂ (· + ·) (bern_congr fun X hx => by rw [hB X hx])
      (bern_congr fun X hx => by rw [hK X hx])

structure Penalized (t : ℕ) (V : Edge) (T U : Table) (r : ℝ) : Prop extends Oriented t V T U where
  best : ∀ R : Table, Oriented t V T R → T.objective t V r R ≤ T.objective t V r U

theorem penalized_exists (h : Standard t V T) (r : ℝ) : ∃ U, Penalized t V T U r := by
  classical
  let S := T.objective t V r '' {U | Oriented t V T U}
  have hf : S.Finite := (finite_objective T V t r).subset (Set.image_subset_range _ _)
  have hn : T.objective t V r T ∈ S := ⟨T,h.oriented,rfl⟩
  obtain ⟨a,ha,hmax⟩ := hf.toFinset.exists_max_image id
    ⟨_,hf.mem_toFinset.mpr hn⟩
  obtain ⟨U,hU,rfl⟩ := hf.mem_toFinset.mp ha
  exact ⟨U,⟨hU,fun R hR => hmax _ (hf.mem_toFinset.mpr ⟨R,hR,rfl⟩)⟩⟩

theorem Penalized.near (ht : 3 ≤ t) (hu : Upper t) (hT : Standard t V T)
    (h : Penalized t V T U r) :
    (1-x t)*r*T.dist t V U ≤ x t - T.value t V := by
  have h₁ := h.best _ hT.oriented
  rw [Table.objective,Table.objective,dist_self] at h₁
  have hx : 0 ≤ 1-x t := by linarith [(phase_bounds ht).2,(probs ht).1,(probs ht).2.2]
  linarith only [hu V U h.legal h.nest,Table.value_gain ht T V,Table.value_gain ht U V,
    mul_le_mul_of_nonneg_left h₁ hx]

theorem Penalized.local_bound (ht : 3 ≤ t) (hr : 0 ≤ r)
    (h : Penalized t V T U r) (hi : i ∈ V) (hj : j ∈ V) (hu : T.Up V i) (hd : ¬ T.Up V j) :
    coeff (p t) V (U.tilt (odds t)) {i,j} ≤
      r * (prob t (V.erase j) (U.dropHigh j) + prob t (V.erase j) (U.dropLow j)) := by
  have hne : i ≠ j := fun he => hd (he ▸ hu)
  have h₀ := h.best _ (h.toOriented.restore hi hj hu hd)
  have h₁ := restore_dist_bound ht hi hj hne (h.inc i hi hu) (h.dec j hj hd)
  rw [Table.objective,Table.objective] at h₀
  rw [← restore_gain ht hi hj hne]
  linarith only [h₀,mul_le_mul_of_nonneg_left (dist_tri ht V T U (restore U i j)) hr,
    mul_le_mul_of_nonneg_left h₁ hr]

end
end FixT
