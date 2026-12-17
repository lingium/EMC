module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Sqrt
public import FixK.Shift
public import FixK.CoverMesh

/-!
# Common covers for fixed rank

The mesh argument gives a bound for all shifted, cross-dependent systems.
No lower bound on the family sizes is needed. If a menu becomes empty
after removing the initial interval, that interval already covers its color.
-/

@[expose] public section

open Finset LargeKT

namespace FixK

variable {n k t h d D : ℕ} {F : Fin t → Family}

/-- The error is the additive slack in the total weight, before dividing by t. -/
structure Cover (n k : ℕ) {t : ℕ} (F : Fin t → Family) (error : ℝ) where
  w : ℕ → ℝ
  a : Fin t → ℝ
  sorted : Antitone w
  nonneg : ∀ v, 0 ≤ w v
  le_one : ∀ v, w v ≤ 1
  support : ∀ v, k*t ≤ v → w v = 0
  threshold_nonneg : ∀ i, 0 ≤ a i
  threshold_le : ∀ i, a i ≤ 1
  top : ∃ i, a i = 1
  budget : ∑ v ∈ range n, w v ≤ error + ∑ i, a i
  edge : ∀ i, ∀ E ∈ F i, a i ≤ ∑ v ∈ E, w v

variable {δ : ℝ}

/-- Normalization by the largest color threshold and truncation at one. -/
private theorem normalize_cover (hn : k*t ≤ n) (hh : h ≤ k*t) (hδ : (h : ℝ) ≤ δ)
    (p : ℕ → ℝ) (b : Fin t → ℝ) (hp : Antitone p)
    (hp0 : ∀ v, 0 ≤ p v) (hpt : ∀ v, k*t ≤ v → p v = 0)
    (hb : ∀ i, 0 ≤ b i) (hbudget : ∑ v ∈ range n \ range h, p v < ∑ i, b i)
    (hedge : ∀ i, ∀ E ∈ F i, Disjoint E (range h) → b i ≤ ∑ v ∈ E, p v) :
    Nonempty (Cover n k F δ) := by
  have hpos : 0 < ∑ i, b i := lt_of_le_of_lt (sum_nonneg fun v _ => hp0 v) hbudget
  have hi : ∃ i, 0 < b i := by
    by_contra! hle
    exact hpos.not_ge (sum_nonpos fun i _ => hle i)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, -, hmax⟩ := exists_max_image univ b ⟨i, mem_univ _⟩
  have hj := hi.trans_le (hmax i (mem_univ _))
  let w (v : ℕ) : ℝ := if v < h then 1 else min 1 (p v / b j)
  have hnw (v : ℕ) : 0 ≤ w v := by
    unfold w
    split
    · exact zero_le_one
    · exact le_min zero_le_one (div_nonneg (hp0 v) hj.le)
  have huw (v : ℕ) : w v ≤ 1 := by
    unfold w
    split
    · exact le_rfl
    · exact min_le_left ..
  have hua (i : Fin t) : b i / b j ≤ 1 := (div_le_one hj).mpr (hmax _ (mem_univ _))
  refine ⟨⟨w, fun i => b i / b j, ?_, hnw, huw, ?_, fun i => div_nonneg (hb i) hj.le,
    hua, ⟨j, div_self hj.ne'⟩, ?_, ?_⟩⟩
  · intro x y hxy
    by_cases hx : x < h
    · simpa only [w, ite_eq_left hx] using huw y
    · have hy : ¬y < h := fun h' => hx (hxy.trans_lt h')
      simp only [w, ite_eq_right hx, ite_eq_right hy]
      exact min_le_min le_rfl (div_le_div_of_nonneg_right (hp hxy) hj.le)
  · intro v hv
    simp [w, not_lt.mpr (hh.trans hv), hpt v hv]
  · have htail : ∑ v ∈ range n \ range h, w v ≤ ∑ i, b i / b j := by
      calc
        _ ≤ ∑ v ∈ range n \ range h, p v / b j := by
          refine sum_le_sum fun v hv => ?_
          rw [show w v = min 1 (p v / b j) from
            ite_eq_right (mt mem_range.mpr (mem_sdiff.mp hv).2)]
          exact min_le_right ..
        _ ≤ _ := by
          rw [← Finset.sum_div, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right hbudget.le hj.le
    rw [← sum_sdiff (range_mono (hh.trans hn)) (f := w), add_comm]
    refine add_le_add ?_ htail
    calc
      _ ≤ ∑ _v ∈ range h, (1 : ℝ) := sum_le_sum fun v _ => huw v
      _ = h := by simp
      _ ≤ δ := hδ
  · intro i E he
    by_cases hfull : ∃ v ∈ E, w v = 1
    · obtain ⟨v, hv, hw⟩ := hfull
      exact (hua i).trans (hw ▸ single_le_sum (f := w) (fun v _ => hnw v) hv)
    push Not at hfull
    have hsmall (v : ℕ) (hv : v ∈ E) : h ≤ v :=
      le_of_not_gt (fun hlt => hfull v hv (ite_eq_left hlt))
    have hdis : Disjoint E (range h) := disjoint_left.mpr
      fun v hv hmem => (hsmall v hv).not_gt (mem_range.mp hmem)
    calc
      _ ≤ (∑ v ∈ E, p v) / b j := div_le_div_of_nonneg_right (hedge i E he hdis) hj.le
      _ = _ := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun v hv => ?_
        by_cases hle : p v / b j ≤ 1
        · simp [w, not_lt.mpr (hsmall v hv), min_eq_right hle]
        · exact (hfull v hv (by
            simp [w, not_lt.mpr (hsmall v hv), min_eq_left (le_of_not_ge hle)])).elim

/-- The finite cover theorem with an explicit grid. -/
theorem cover_of_mesh (hn : k*t ≤ n) (hd : 0 < d) (hD : k*t ≤ D*d)
    (hbuffer : 2*D*k ≤ d) (hstart : 2*d ≤ k*t) (hδ : ((2*d : ℕ) : ℝ) ≤ δ)
    (hF : ∀ i, F i ⊆ slice n k) (hs : ∀ i, Shifted (F i)) (hno : ¬ HasRainbow F) :
    Nonempty (Cover n k F δ) := by
  classical
  let G (i : Fin t) := (F i).filter fun E => Disjoint E (range (2*d))
  by_cases hne : ∀ i, (G i).Nonempty
  · obtain ⟨p, hp, hp0, hpt, hsep⟩ := mesh_prices hF hs hno hd hD hbuffer hstart
    have hmin (i : Fin t) := exists_min_image (G i) (fun E => ∑ v ∈ E, p v) (hne i)
    choose A hA hmin using hmin
    refine normalize_cover hn hstart hδ p (fun i => ∑ v ∈ A i, p v) hp hp0 hpt
      (fun i => sum_nonneg fun v _ => hp0 v)
      (hsep A (fun i => (mem_filter.mp (hA i)).1) (fun i => (mem_filter.mp (hA i)).2)) ?_
    exact fun i E he hd => hmin i E (mem_filter.mpr ⟨he, hd⟩)
  · push Not at hne
    obtain ⟨j, hj⟩ := hne
    refine normalize_cover hn hstart hδ (fun _ => 0) (fun i => if i = j then 1 else 0)
      (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (by intro i; split <;> simp) (by simp) ?_
    intro i E he hd
    have hne : i ≠ j := by
      rintro rfl
      exact (nonempty_iff_ne_empty.mp ⟨E, mem_filter.mpr ⟨he, hd⟩⟩) hj
    simp [hne]

/-- A square-root error, uniform in the ground size. -/
theorem cover_sqrt (hk : 2 ≤ k) (ht : 64 ≤ t) (hn : k*t ≤ n)
    (hF : ∀ i, F i ⊆ slice n k) (hs : ∀ i, Shifted (F i)) (hno : ¬ HasRainbow F) :
    Nonempty (Cover n k F (8 * k * Nat.sqrt t)) := by
  have hsqrt : 8 ≤ Nat.sqrt t := Nat.le_sqrt.mpr ht
  let D := Nat.sqrt t + 1
  let d := 2*D*k
  have hp : 0 < d := by unfold d D; positivity
  have hcover : k*t ≤ D*d := by
    have hx : t < D*D := Nat.lt_succ_sqrt t
    exact (Nat.mul_le_mul_left k hx.le).trans (by unfold d; nlinarith)
  have hb : 2*d ≤ 8*k*Nat.sqrt t := by
    unfold d D
    nlinarith
  have hstart : 2*d ≤ k*t := by
    apply hb.trans
    rw [mul_comm 8 k, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hsqrt).trans (Nat.sqrt_le t))
  exact cover_of_mesh hn hp hcover le_rfl hstart (by exact_mod_cast hb) hF hs hno

/-- The common cover lemma with arbitrary relative error. -/
theorem common_cover (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t n, T ≤ t → k*t ≤ n →
      ∀ F : Fin t → Family, (∀ i, F i ⊆ slice n k) → (∀ i, Shifted (F i)) →
        ¬ HasRainbow F → Nonempty (Cover n k F (ε*t)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * k / ε)
  refine ⟨64 + m*m, by omega, ?_⟩
  intro t n ht hn F hF hs hno
  obtain ⟨c⟩ := cover_sqrt hk (by omega) hn hF hs hno
  have hle : 8 * k * (Nat.sqrt t : ℝ) ≤ ε * t := by
    have hroot : (m : ℝ) ≤ Nat.sqrt t := Nat.cast_le.mpr (Nat.le_sqrt.mpr (by omega))
    have hb : (8 : ℝ) * k ≤ ε * Nat.sqrt t := (div_le_iff₀' hε).mp (hm.le.trans hroot)
    have hc : (Nat.sqrt t : ℝ) * Nat.sqrt t ≤ t := by exact_mod_cast Nat.sqrt_le t
    exact (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc hε.le)
  exact ⟨{c with budget := c.budget.trans (add_le_add_left hle _)}⟩

end FixK
