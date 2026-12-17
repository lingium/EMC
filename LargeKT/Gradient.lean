module

public import Common.Variance

/-! A transposition derivative intertwines disjoint sampling in ranks k and k - 1. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q U A : Edge} {i j k d : ℕ} {f : Edge → ℝ}

def reduced (Q : Edge) (i j : ℕ) : Edge := (Q.erase i).erase j

def grad (i j : ℕ) (f : Edge → ℝ) (A : Edge) := f (insert i A) - f (insert j A)

def hitRatio (Q : Edge) (k : ℕ) : ℝ := k / ((#Q - k : ℕ) : ℝ)

theorem reduced_card (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) :
    #(reduced Q i j) = #Q - 2 := by
  rw [reduced, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩), card_erase_of_mem hi]
  omega

theorem reduced_size (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) (hk : 2 ≤ k)
    (hd : 1 ≤ d) (h : d * k ≤ #Q - k) :
    d * (k - 1) ≤ #(reduced Q i j) - (k - 1) := by
  have hp := Nat.le_mul_of_pos_left k hd
  rw [reduced_card hi hj hij, Nat.mul_sub, Nat.mul_one]
  omega

private theorem sum_powerset_insert (hj : j ∉ U) (hk : 1 ≤ k) (f : Edge → ℝ) :
    ∑ D ∈ (insert j U).powersetCard k, f D =
      (∑ D ∈ U.powersetCard k, f D) + ∑ D ∈ U.powersetCard (k - 1), f (insert j D) := by
  let L := (U.powersetCard (k - 1)).image (insert j)
  have hjd {D} (hd : D ∈ U.powersetCard (k - 1)) : j ∉ D :=
    fun h => hj ((mem_powersetCard.mp hd).1 h)
  have hu : (insert j U).powersetCard k = U.powersetCard k ∪ L := by
    ext D
    constructor
    · intro h
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
      by_cases h' : j ∈ D
      · refine mem_union.mpr (.inr (mem_image.mpr ⟨D.erase j, mem_powersetCard.mpr ⟨?_,
          by rw [card_erase_of_mem h', hc]⟩, insert_erase h'⟩))
        intro x hx
        exact (mem_insert.mp (hs (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      · exact mem_union.mpr (.inl (mem_powersetCard.mpr ⟨fun x hx =>
          (mem_insert.mp (hs hx)).resolve_left (ne_of_mem_of_not_mem hx h'), hc⟩))
    · intro h
      rcases mem_union.mp h with h | h
      · exact powersetCard_mono (subset_insert ..) h
      obtain ⟨B, hb, rfl⟩ := mem_image.mp h
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hb
      exact mem_powersetCard.mpr ⟨insert_subset_insert j hs,
        by rw [card_insert_of_notMem (hjd hb), hc, Nat.sub_add_cancel hk]⟩
  have hdis : Disjoint (U.powersetCard k) L := by
    apply disjoint_left.mpr
    intro D hd h
    obtain ⟨B, _, rfl⟩ := mem_image.mp h
    exact hj ((mem_powersetCard.mp hd).1 (mem_insert_self ..))
  have hinj : Set.InjOn (fun A : Edge => insert j A) ↑(U.powersetCard (k - 1)) := by
    intro B hb C hc he
    have hh := congrArg (fun D : Edge => D.erase j) he
    simpa only [erase_insert (hjd hb), erase_insert (hjd hc)] using hh
  rw [hu, sum_union hdis, show L = _ from rfl, sum_image hinj]

theorem avg_insert_diff (hi : i ∉ U) (hj : j ∉ U) (hk : 1 ≤ k)
    (hu : k ≤ #U + 1) (f : Edge → ℝ) :
    av ((insert j U).powersetCard k) f - av ((insert i U).powersetCard k) f =
      -(k / ((#U : ℝ) + 1)) * av (U.powersetCard (k - 1)) (grad i j f) := by
  have h1 : 0 < (#U + 1).choose k := Nat.choose_pos hu
  have hc := Nat.add_one_mul_choose_eq (#U) (k - 1)
  rw [Nat.sub_add_cancel hk] at hc
  have h2 := Nat.choose_pos (show k - 1 ≤ #U by omega)
  have hp : (0 : ℝ) < (#U + 1).choose k := Nat.cast_pos.mpr h1
  have hp' : (0 : ℝ) < (#U).choose (k - 1) := Nat.cast_pos.mpr h2
  have hcast : ((#U : ℝ) + 1) * (#U).choose (k - 1) =
      ((#U + 1).choose k : ℝ) * k := by exact_mod_cast hc
  have hU : 0 < (#U : ℝ) + 1 := by positivity
  rw [av, av, av, sum_powerset_insert hj hk, sum_powerset_insert hi hk, card_powersetCard,
    card_powersetCard, card_powersetCard, card_insert_of_notMem hj, card_insert_of_notMem hi]
  unfold grad
  rw [sum_sub_distrib, ← sub_div, add_sub_add_left_eq_sub]
  field_simp
  rw [mul_assoc, hcast]
  ring

theorem grad_kernel (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) (hk : 2 ≤ k)
    (hsize : 2 * k ≤ #Q) (ha : A ∈ (reduced Q i j).powersetCard (k - 1))
    (d : ℝ) (f : Edge → ℝ) :
    grad i j (kernel Q k d f) A =
      -(d * hitRatio Q k) * av ((reduced Q i j \ A).powersetCard (k - 1)) (grad i j f) := by
  let U := reduced Q i j \ A
  have hsa := (mem_powersetCard.mp ha).1
  have hia : i ∉ A := fun h => notMem_erase _ _ (mem_erase.mp (hsa h)).2
  have hja : j ∉ A := fun h => notMem_erase _ _ (hsa h)
  have hiu : i ∉ U := by simp [U, reduced]
  have hju : j ∉ U := by simp [U, reduced]
  have hu : #U + 1 = #Q - k := by
    unfold U
    rw [complement_size ha, reduced_card hi hj hij]
    omega
  have hl : Q \ insert i A = insert j U := by
    ext x
    simp only [U, reduced, mem_sdiff, mem_insert, mem_erase]
    grind
  have hr : Q \ insert j A = insert i U := by
    ext x
    simp only [U, reduced, mem_sdiff, mem_insert, mem_erase]
    grind
  change d * av ((Q \ insert i A).powersetCard k) f -
    d * av ((Q \ insert j A).powersetCard k) f = _
  rw [hl, hr, ← mul_sub, avg_insert_diff hiu hju (by omega : 1 ≤ k) (by omega),
    hitRatio, ← hu, Nat.cast_add, Nat.cast_one]
  change d * (-(k / ((#U : ℝ) + 1)) * av (U.powersetCard (k - 1)) (grad i j f)) =
    -(d * (k / ((#U : ℝ) + 1))) * av (U.powersetCard (k - 1)) (grad i j f)
  ring

/-- Polynomial in scaled disjoint sampling whose constant-free first-degree
eigenspace is annihilated. -/
def cancelled (Q : Edge) (k d : ℕ) (f : Edge → ℝ) (A : Edge) : ℝ :=
  (d / 2 : ℝ) * (kernel Q k d (kernel Q k d f) A +
    ((d : ℝ) * hitRatio Q k) * kernel Q k d f A)

theorem grad_cancelled (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) (hk : 2 ≤ k)
    (hsize : 2 * k ≤ #Q) (ha : A ∈ (reduced Q i j).powersetCard (k - 1))
    (d : ℕ) (f : Edge → ℝ) :
    let g := kernel (reduced Q i j) (k - 1) d (grad i j f)
    grad i j (cancelled Q k d f) A =
      ((d : ℝ) * hitRatio Q k)^2 / 2 *
      (kernel (reduced Q i j) (k - 1) 1 g A - g A) := by
  dsimp only
  let T := kernel Q k d
  let R := reduced Q i j
  let S := (R \ A).powersetCard (k - 1)
  let a := (d : ℝ) * hitRatio Q k
  have h₁ : grad i j (T f) A = -a * av S (grad i j f) :=
    grad_kernel hi hj hij hk hsize ha _ _
  have h₂ : grad i j (T (T f)) A = -a * av S (grad i j (T f)) :=
    grad_kernel hi hj hij hk hsize ha _ _
  have h₃ : av S (grad i j (T f)) = av S (fun D =>
      -a * av ((R \ D).powersetCard (k - 1)) (grad i j f)) := by
    apply av_congr
    intro D hd
    exact grad_kernel hi hj hij hk hsize (powersetCard_mono (sdiff_subset ..) hd) _ _
  have h₄ : grad i j (cancelled Q k d f) A =
      (d / 2 : ℝ) * (grad i j (T (T f)) A + a * grad i j (T f) A) := by
    dsimp [grad, cancelled, T, a]
    ring
  rw [h₄, h₂, h₃, h₁, av_smul]
  change _ = a^2 / 2 * (1 * av S (fun D => (d : ℝ) *
    av ((R \ D).powersetCard (k - 1)) (grad i j f)) - (d : ℝ) * av S (grad i j f))
  rw [av_smul]
  ring

end

end LargeKT
