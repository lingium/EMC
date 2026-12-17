module

public import LargeKT.NormalCell

/-! Independent sampling on a finite ground set. -/

@[expose] public section

open Finset

namespace LargeKT.Bridge

noncomputable section

def weight (p : ℝ) (U E : Edge) := p^#E * (1-p)^(#U-#E)

def bern (p : ℝ) (U : Edge) (f : Edge → ℝ) :=
  ∑ E ∈ U.powerset, weight p U E * f E

def centeredCount (p : ℝ) (U E : Edge) := (#E : ℝ) - #U * p

variable {p : ℝ} {U V : Edge} {f g : Edge → ℝ}

theorem weight_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (U E : Edge) : 0 ≤ weight p U E :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem bern_congr (h : ∀ E ⊆ U, f E = g E) : bern p U f = bern p U g :=
  sum_congr rfl fun E he => congrArg _ (h E (mem_powerset.mp he))

theorem bern_le (hp : 0 ≤ p) (hp' : p ≤ 1) (h : ∀ E ⊆ U, f E ≤ g E) :
    bern p U f ≤ bern p U g :=
  sum_le_sum fun E he => mul_le_mul_of_nonneg_left (h E (mem_powerset.mp he)) (weight_nonneg hp hp' ..)

theorem bern_add (p : ℝ) (U : Edge) (f g : Edge → ℝ) :
    bern p U (fun E => f E + g E) = bern p U f + bern p U g := by
  simp only [bern, mul_add, sum_add_distrib]

theorem bern_sub (p : ℝ) (U : Edge) (f g : Edge → ℝ) :
    bern p U (fun E => f E - g E) = bern p U f - bern p U g := by
  simp only [bern, mul_sub, sum_sub_distrib]

theorem bern_mul (p : ℝ) (U : Edge) (c : ℝ) (f : Edge → ℝ) :
    bern p U (fun E => c * f E) = c * bern p U f := by
  unfold bern
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem bern_sum {ι : Type*} (p : ℝ) (U : Edge) (S : Finset ι) (f : ι → Edge → ℝ) :
    bern p U (fun E => ∑ i ∈ S, f i E) = ∑ i ∈ S, bern p U (f i) := by
  simp only [bern, mul_sum]
  rw [sum_comm]

theorem bern_card (p : ℝ) (U : Edge) (f : ℕ → ℝ) :
    bern p U (fun E => f #E) = ∑ c ∈ range (#U+1), binWeight #U p c * f c := by
  unfold bern weight
  rw [sum_powerset_apply_card (fun c => p^c * (1-p)^(#U-c) * f c)]
  refine sum_congr rfl ?_
  intro c _
  rw [nsmul_eq_mul, binWeight]
  ring

theorem bern_one (p : ℝ) (U : Edge) : bern p U (fun _ => 1) = 1 := by
  rw [bern_card p U (fun _ => 1)]
  have h := add_pow p (1-p) (#U)
  rw [add_sub_cancel, one_pow] at h
  apply Eq.trans _ h.symm
  exact sum_congr rfl fun c _ => by unfold binWeight; ring

theorem bern_const (p : ℝ) (U : Edge) (x : ℝ) : bern p U (fun _ => x) = x := by
  simpa [bern_one] using bern_mul p U x (fun _ => 1)

theorem split_bern (hd : Disjoint U V) (p : ℝ) (f : Edge → ℝ) :
    bern p (U ∪ V) f = bern p U (fun A => bern p V (fun B => f (A ∪ B))) := by
  classical
  have hdec {A B : Edge} (ha : A ⊆ U) (hb : B ⊆ V) :
      (A ∪ B) ∩ U = A ∧ (A ∪ B) ∩ V = B := by
    rw [union_inter_distrib_right, union_inter_distrib_right,
      inter_eq_left.mpr ha, inter_eq_left.mpr hb,
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hb),
      disjoint_iff_inter_eq_empty.mp (hd.mono_left ha)]
    simp
  unfold bern
  simp_rw [mul_sum]
  rw [← sum_product' _ _ (fun A B => weight p U A * (weight p V B * f (A ∪ B)))]
  symm
  refine sum_bij' (fun ab _ => ab.1 ∪ ab.2) (fun E _ => (E ∩ U, E ∩ V)) ?_ ?_ ?_ ?_ ?_
  · intro ab hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
  · exact fun _ _ => mem_product.mpr ⟨mem_powerset.mpr (inter_subset_right ..),
      mem_powerset.mpr (inter_subset_right ..)⟩
  · rintro ⟨A, B⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    obtain ⟨h1, h2⟩ := hdec (mem_powerset.mp ha) (mem_powerset.mp hb)
    exact Prod.ext h1 h2
  · intro E he
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp he)]
  · rintro ⟨A, B⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    have ha' : A ⊆ U := mem_powerset.mp ha
    have hb' : B ⊆ V := mem_powerset.mp hb
    dsimp only
    have he : #U + #V - (#A + #B) = #U - #A + (#V - #B) := by
      have := card_le_card ha'
      have := card_le_card hb'
      omega
    unfold weight
    rw [card_union_of_disjoint hd, card_union_of_disjoint (hd.mono ha' hb'), he, pow_add, pow_add]
    ring

theorem bern_marginal (h : V ⊆ U) (p : ℝ) (f : Edge → ℝ) :
    bern p U (fun E => f (E ∩ V)) = bern p V f := by
  have hd : Disjoint V (U \ V) := disjoint_sdiff_self_right
  have he := split_bern hd p (fun E => f (E ∩ V))
  rw [union_sdiff_of_subset h] at he
  rw [he]
  refine bern_congr fun A ha => ?_
  apply Eq.trans _ (bern_const p (U \ V) (f A))
  refine bern_congr fun B hb => ?_
  rw [union_inter_distrib_right, inter_eq_left.mpr ha,
    disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hb), union_empty]

theorem bern_insert {v : ℕ} (hv : v ∉ U) (p : ℝ) (f : Edge → ℝ) :
    bern p (insert v U) f =
      bern p U (fun A => (1-p) * f A + p * f (insert v A)) := by
  rw [← union_singleton, split_bern (disjoint_singleton_right.mpr hv)]
  apply bern_congr
  intro A _
  rw [bern, show ({v} : Edge).powerset = {∅, {v}} by
    rw [show ({v} : Edge) = insert v ∅ by rfl, powerset_insert]; simp]
  simp [weight, union_singleton, add_comm]

private theorem centered_insert {v : ℕ} (hv : v ∉ U) (p : ℝ) (f : ℝ → ℝ) :
    bern p (insert v U) (fun E => f (centeredCount p (insert v U) E)) =
      bern p U (fun A => (1-p) * f (centeredCount p U A - p) +
        p * f (centeredCount p U A + (1-p))) := by
  rw [bern_insert hv]
  apply bern_congr
  intro A ha
  have hvA := fun h => hv (ha h)
  have h₁ : centeredCount p (insert v U) A = centeredCount p U A - p := by
    rw [centeredCount, centeredCount, card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    ring
  have h₂ : centeredCount p (insert v U) (insert v A) = centeredCount p U A + (1-p) := by
    rw [centeredCount, centeredCount, card_insert_of_notMem hv, card_insert_of_notMem hvA]
    push_cast
    ring
  rw [h₁, h₂]

theorem bern_mean (p : ℝ) (U : Edge) : bern p U (centeredCount p U) = 0 := by
  induction U using Finset.induction_on with
  | empty => simp [bern, centeredCount]
  | @insert v U hv ih =>
    rw [centered_insert hv p (fun x => x)]
    apply Eq.trans _ ih
    exact bern_congr fun A _ => by ring

theorem bern_variance (p : ℝ) (U : Edge) :
    bern p U (fun A => (centeredCount p U A)^2) = #U * p * (1-p) := by
  induction U using Finset.induction_on with
  | empty => simp [bern, centeredCount]
  | @insert v U hv ih =>
    rw [centered_insert hv p (fun x => x^2)]
    apply Eq.trans (b := bern p U (fun A => (centeredCount p U A)^2 + p*(1-p)))
    · exact bern_congr fun A _ => by ring
    rw [bern_add, ih, bern_const, card_insert_of_notMem hv]
    push_cast
    ring

theorem bern_fourth (hp : 0 ≤ p) (hp' : p ≤ 1) (U : Edge) :
    bern p U (fun A => (centeredCount p U A)^4) ≤ #U * p + 3*(#U * p)^2 := by
  induction U using Finset.induction_on with
  | empty => simp [bern, centeredCount]
  | @insert v U hv ih =>
    rw [centered_insert hv p (fun x => x^4)]
    let X := centeredCount p U
    let c := 4*p*(1-p)*(1-2*p)
    have h₁ : (1-p)*p^4 + p*(1-p)^4 ≤ p := by
      have h0 := sub_nonneg.mpr hp'
      have h3 := pow_le_pow_of_le_one h0 (by linarith) (by decide : 2 ≤ 4)
      have h4 := pow_le_pow_of_le_one hp hp' (by decide : 2 ≤ 4)
      nlinarith [mul_le_mul_of_nonneg_left h3 hp, mul_le_mul_of_nonneg_left h4 h0]
    apply le_trans (b := bern p U (fun A => (X A)^4 + 6*p*(X A)^2 + c * X A + p))
    · apply bern_le hp hp'
      intro A _
      unfold c X
      linarith [mul_nonneg (sq_nonneg p) (sq_nonneg (centeredCount p U A))]
    unfold X
    rw [bern_add, bern_add, bern_add, bern_mul, bern_mul, bern_mean, bern_const, bern_variance,
      card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #U) (pow_nonneg hp 3), sq_nonneg p]

end

end LargeKT.Bridge
