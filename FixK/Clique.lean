module

public import FixK.CliqueScale
public import FixK.System

/-!
# Exclusion of the clique endpoint at fixed rank

A strict obstruction cannot approach the initial clique in average
outside mass when the ambient slice has size at most 1.7 times that of
the clique. The proof does not require an equality classification.
-/

@[expose] public section

open Finset LargeKT SharpTailMatching.Matching

namespace FixK

theorem colored_sdiff {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (C : Finset ι) (F G : ι → Finset (Finset α)) :
    colored C F \ colored C G = colored C (fun i => F i \ G i) := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    obtain ⟨i, hi, E, hE, rfl⟩ := mem_colored.mp he
    exact mem_colored.mpr ⟨i, hi, E, mem_sdiff.mpr ⟨hE, fun h =>
      hn (mem_colored.mpr ⟨i, hi, E, h, rfl⟩)⟩, rfl⟩
  · intro he
    obtain ⟨i, hi, E, hE, rfl⟩ := mem_colored.mp he
    obtain ⟨hf, hg⟩ := mem_sdiff.mp hE
    refine mem_sdiff.mpr ⟨mem_colored.mpr ⟨i, hi, E, hf, rfl⟩, ?_⟩
    intro h
    obtain ⟨j, -, J, hj, heq⟩ := mem_colored.mp h
    obtain rfl := color_unique heq
    exact hg ((attach_injective _ heq) ▸ hj)

namespace Clique

def systemEdges (s : System) := colored univ s.b.F

def reference (s : System) :=
  allRows (univ : Finset (Fin s.t)) (range (s.k*s.t-1)) s.k

theorem outside_mass (s : System) :
    s.outsideClique = (#(systemEdges s \ reference s) : ℝ) /
      (s.b.n.choose s.k * (s.t : ℝ)) := by
  rw [systemEdges, reference, allRows, colored_sdiff, card_colored, Nat.cast_sum]
  unfold System.outsideClique System.mean mass
  have hsub (i) : s.b.F i \ LargeKT.slice (s.k*s.t-1) s.k ⊆ LargeKT.slice s.b.n s.k :=
    sdiff_subset.trans (s.b.uniform i)
  simp_rw [fun i => inter_eq_right.mpr (hsub i), card_slice]
  rw [← Finset.sum_div, div_div]
  rfl

theorem missing_le (s : System) :
    #(reference s \ systemEdges s) ≤ #(systemEdges s \ reference s) := by
  have hsize : #(reference s) ≤ #(systemEdges s) := by
    rw [reference, allRows_size, card_range, card_fin, systemEdges, card_colored]
    simp_rw [s.b.size]
    rw [sum_const, card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_left _ ((le_max_left (clique s.k s.t) (star s.b.n s.k s.t)).trans
      (Nat.le_succ _))
  rw [card_sdiff, card_sdiff, inter_comm]
  exact Nat.sub_le_sub_right hsize _

noncomputable def distance (k : ℕ) : ℝ := 1 / (160 * (cliqueScale k : ℝ) * (k+1 : ℝ))

theorem distance_pos (k : ℕ) : 0 < distance k := by
  have hp : 0 < cliqueScale k := (by decide : 0 < 2).trans_le (scale_pos k)
  unfold distance
  positivity

theorem small_outside (s : System) (ht : cliqueStart s.k ≤ s.t)
    (hn : 10*s.b.n.choose s.k ≤ 17*clique s.k s.t)
    (hd : s.outsideClique < distance s.k) :
    (s.k+1) * #(systemEdges s \ reference s) <
      (s.t / cliqueScale s.k) * (clique s.k s.t / 20) := by
  have hk := s.b.hk
  have htr : 0 < s.t := (by decide : 0 < 2).trans_le s.b.ht
  have hn' := Nat.choose_pos ((Nat.le_mul_of_pos_right _ htr).trans s.b.hn)
  have hscale : 0 < cliqueScale s.k := (by decide : 0 < 2).trans_le (scale_pos s.k)
  have hc := (clique_scale_lower hk ht).1
  have hb : s.b.n.choose s.k ≤ 80 * (clique s.k s.t / 20) := by omega
  rw [outside_mass, distance, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hd
  have he : #(systemEdges s \ reference s) * (160 * cliqueScale s.k * (s.k+1)) <
      s.b.n.choose s.k * s.t := by exact_mod_cast hd
  have hz := he.trans_le (Nat.mul_le_mul hb (scale_size ht).2.2)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (160 * cliqueScale s.k))
  convert hz using 1 <;> ring

theorem no_close (s : System) (ht : cliqueStart s.k ≤ s.t)
    (hn : 10*s.b.n.choose s.k ≤ 17*clique s.k s.t) :
    distance s.k ≤ s.outsideClique := by
  by_contra! hd
  let C := clique s.k s.t
  let m := s.t / cliqueScale s.k
  have hk := s.b.hk
  have hc := (clique_scale_lower hk ht).1
  have ho := small_outside s ht hn hd
  have hd' := (Nat.mul_le_mul_left _ (missing_le s)).trans_lt ho
  have hm : #(reference s \ systemEdges s) ≤ m * s.b.n.choose s.k := by
    have hs : C ≤ s.b.n.choose s.k := Nat.choose_le_choose _
      ((Nat.sub_le ..).trans s.b.hn)
    exact ((Nat.le_mul_of_pos_left _ (Nat.succ_pos s.k)).trans hd'.le).trans
      (Nat.mul_le_mul_left _ ((Nat.div_le_self ..).trans hs))
  have hi : CliqueInput univ (range s.b.n) (range (s.k*s.t-1)) (systemEdges s)
      s.k s.t s.b.n m (9*C/10) (C/20) (reciprocal s.k) := by
    refine ⟨by omega, (scale_size ht).1, card_fin _, card_range _, s.b.hn, card_range _,
      range_mono ((Nat.sub_le ..).trans s.b.hn), colored_subset (fun i _ => s.b.uniform i),
      ?_, by unfold C; omega, deletion_scale hk ht, by omega, augmentation_scale hk ht s.upper_size,
      (clique_scale_lower hk ht).2, hd', ho, completion_scale ht s.upper_size hm⟩
    intro i hi
    rw [systemEdges, color_degree hi, s.b.size]
    exact Nat.lt_succ_of_le (le_max_left (clique s.k s.t) _)
  obtain ⟨P, hP, hp, hs⟩ := hi.matching
  obtain ⟨A, ha, hpair⟩ := rainbow_of_colored hP hp (hs.trans (card_fin _).symm)
  exact s.b.free ⟨A, fun i => ha i (mem_univ _),
    fun _ _ h => hpair _ (mem_univ _) _ (mem_univ _) h⟩

end Clique

/-- Uniform exclusion of the clique endpoint, for each fixed rank. -/
theorem no_near_clique (k : ℕ) (_hk : 2 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℕ, ∀ s : System, s.k = k → T ≤ s.t →
      10*s.b.n.choose s.k ≤ 17*clique s.k s.t → ε ≤ s.outsideClique := by
  refine ⟨Clique.distance k, Clique.distance_pos k, cliqueStart k, ?_⟩
  rintro s rfl ht hn
  exact Clique.no_close s ht hn

end FixK
