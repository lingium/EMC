module

public import FixT.HeadMass

/-! A dimension-free separation of the star endpoint from
other near-optimal configurations. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {V H : Edge} {s : ℕ} {T : Table} {α β : ℝ}

theorem Table.head_sum (hs : 3 ≤ s) (hh : #H = s)
    (hi : ∀ i ∈ H, T.Up V i) {A : Edge} (ha : A ⊆ V \ H) :
    0 ≤ T.headMiss s H A ∧ T.F (s+1) A + T.headMiss s H A ≤ 1 := by
  have ht : 3 ≤ s+1 := by omega
  have hg := (probs hs).1
  constructor
  · exact mul_nonneg hg.le (sum_nonneg fun _ _ => sub_nonneg.mpr (T.F_bounds ht _).2)
  have h : ∑ i ∈ H, (1-T.F (s+1) (insert i A)) ≤ ∑ _i ∈ H, (1-T.F (s+1) A) := by
    refine sum_le_sum fun i hij => sub_le_sub_left ?_ _
    have hpt := hi i hij A (ha.trans (sdiff_subset ..))
    exact T.F_mono ht hpt.1 hpt.2
  have hp : p s * (s:ℝ) = 1 := one_div_mul_cancel (Nat.cast_pos.mpr (by omega : 0 < s)).ne'
  rw [sum_const,hh,nsmul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h hg.le
  rw [← mul_assoc,hp,one_mul] at h'
  unfold headMiss
  linarith only [h']

theorem head_criterion_of_inc (hs : 3 ≤ s) (h : Standard (s+1) V T)
    (hsub : H ⊆ V) (hh : #H = s) (hi : ∀ i ∈ H, T.Up V i) :
    let α := bern (p (s+1)) (V \ H) (T.F (s+1))
    let β := bern (p (s+1)) (V \ H) (T.headMiss s H)
    p s * α/(1+3*p s/2) ≤ α*β + p s/6*((α+β)*(1-α-β)) := by
  let U := V \ H
  let f := T.F (s+1)
  let k := T.headMiss s H
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  have hg' : p s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (by omega : 2 ≤ s))
  have hp {A} (ha : A ⊆ U) := Table.head_sum hs hh hi ha
  have hf (A) : 0 ≤ f A := (T.F_bounds ht A).1
  have h₁ : p s * bern (p (s+1)) U f ≤ pair (p (s+1)) U f (disjointAvg (p s) U k) := by
    rw [pair, ← bern_mul]
    apply bern_le hz.le hz'.le
    intro A ha
    by_cases hb : T.B A
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Table.allocate_head hs h.legal h.nested hsub hh ha hb) (hf _)
    have hk := mt (h.nested A (ha.trans (sdiff_subset ..))) hb
    have hz : f A = 0 := by unfold f; rw [T.F_formula ht,flag_not _ hb,flag_not _ hk]; ring
    rw [hz,mul_zero,zero_mul]
  let F := fun A => f A + k A
  have h₂ : pair (p (s+1)) U F F ≤ bern (p (s+1)) U F :=
    bern_le hz.le hz'.le fun A ha =>
      mul_le_of_le_one_right (add_nonneg (hf A) (hp ha).1) (hp ha).2
  have h₃ := disjoint_average (V := U) (f := f) (h := k) hz hz'
    hg.le hg' he (fun A _ => hf A) (fun _ ha => (hp ha).1)
  refine (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ 1+3*p s/2)).trans (h₃.trans ?_)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold variance
  unfold F at h₂
  rw [bern_add] at h₂
  rw [bern_add]
  linarith only [h₂]

theorem head_criterion (hs : 3 ≤ s) (h : Protected (s+1) V H T) :
    let α := bern (p (s+1)) (V \ H) (T.F (s+1))
    let β := bern (p (s+1)) (V \ H) (T.headMiss s H)
    p s * α/(1+3*p s/2) ≤ α*β + p s/6*((α+β)*(1-α-β)) := by
  exact head_criterion_of_inc hs h.toStandard h.sub (by simpa using h.size) h.inc

theorem head_gap_scalar (hs : 3 ≤ s) (ha : 0 < α) (hab : β ≤ α)
    (h : p s * α/(1+3*p s/2) ≤ α*β + p s/6*((α+β)*(1-α-β))) :
    4*p (s+1)/7 ≤ α := by
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  have hu : p s ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  have hz₁ : p (s+1) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (by omega : 4 ≤ s+1))
  by_cases ha' : 1/4 ≤ α
  · linarith
  have hh : (α+β)*(1-α-β) ≤ (2*α)*(1-2*α) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ 1-3*α-β)]
  have h₁ : p s * α/(1+3*p s/2) ≤ α*α + p s/6*((2*α)*(1-2*α)) :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_left hab ha.le)
      (mul_le_mul_of_nonneg_left hh (by positivity)))
  rw [div_le_iff₀ (by positivity)] at h₁
  have h₂ : 4*p s-3*p s^2 ≤ α*((2+3*p s)*(3-2*p s)) := by
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith only [h₁]
  have h₃ : (1+p s)*p (s+1) = p s := by linarith
  have h₄ : 0 < (2+3*p s)*(3-2*p s) := mul_pos (by positivity) (by linarith)
  apply (mul_le_mul_iff_left₀ h₄).mp
  apply le_trans _ h₂
  apply (mul_le_mul_iff_right₀ (show 0 < 1+p s by positivity)).mp
  linarith only [congrArg (fun x => x*((2+3*p s)*(3-2*p s))) h₃,
    mul_nonneg hg.le (mul_nonneg (show 0 ≤ 1-3*p s by linarith) (show 0 ≤ 4-p s by linarith))]

end
end FixT
