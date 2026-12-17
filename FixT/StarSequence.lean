module

public import FixT.Limits

/-! Failure of head stability forces a uniform, quantitative gap. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {V H : Edge} {T : Table} {s t : ℕ}

theorem head_lower (ht : 3 ≤ t) (V H : Edge) (T : Table) :
    x t * prob t V (fun A => T.B A ∧ Disjoint A H) ≤ bern (p t) (V \ H) (T.F t) := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  rw [prob,← bern_mul,← bern_marginal (sdiff_subset ..)]
  apply bern_le hp.le (by linarith)
  intro A ha
  by_cases he : T.B A ∧ Disjoint A H
  · have hh : A ∩ (V \ H) = A :=
      inter_eq_left.mpr (fun i hi => mem_sdiff.mpr ⟨ha hi,disjoint_left.mp he.2 hi⟩)
    rw [hh,flag_of _ he,T.F_formula ht,flag_of _ he.1]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [(phase_bounds ht).2]) (flag_nonneg _))
  · rw [flag_not _ he,mul_zero]
    exact (T.F_bounds ht _).1

theorem star_sequence (hs : 3 ≤ s) (hu : Upper (s+1)) (hf : ¬ Stable (s+1)) :
    ∃ V H : ℕ → Edge, ∃ T : ℕ → Table, ∃ α : ℝ,
      (∀ n, Protected (s+1) (V n) (H n) (T n)) ∧
      Converges (fun n => (T n).value (s+1) (V n)) (x (s+1)) ∧
      Converges (fun n => prob (s+1) (V n) (T n).B - prob (s+1) (V n) (T n).K) 0 ∧
      Converges (fun n => bern (p (s+1)) (V n \ H n) ((T n).F (s+1))) α ∧
      4*p (s+1)/7 ≤ α := by
  unfold Stable at hf
  push Not at hf
  obtain ⟨ε,hε,hf⟩ := hf
  choose V H T hp hv hm ha using fun n : ℕ => hf (1 / ((n:ℝ)+1)) (by positivity)
  have ht : 3 ≤ s+1 := by omega
  obtain ⟨hz,hq,hzq⟩ := probs ht
  let f := fun n => bern (p (s+1)) (V n \ H n) ((T n).F (s+1))
  let k := fun n => bern (p (s+1)) (V n \ H n) ((T n).headMiss s (H n))
  have h₁ : Converges (fun n => (T n).value (s+1) (V n)) (x (s+1)) := by
    have hh := accuracy.const_sub (x (s+1))
    rw [sub_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds hv
      (fun n => hu _ _ (hp n).legal (hp n).nested)
  have h₂ : Converges (fun n => prob (s+1) (V n) (T n).B - prob (s+1) (V n) (T n).K) 0 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds accuracy
      (fun n => sub_nonneg.mpr (prob_mono ht (hp n).nested)) hm
  have hb (U : Edge) (g : Edge → ℝ) (h : ∀ A ⊆ U, 0 ≤ g A ∧ g A ≤ 1) :
      0 ≤ bern (p (s+1)) U g ∧ bern (p (s+1)) U g ≤ 1 :=
    ⟨(bern_const _ _ 0).ge.trans (bern_le hz.le (by linarith) fun A hA => (h A hA).1),
      (bern_le hz.le (by linarith) fun A hA => (h A hA).2).trans_eq (bern_one ..)⟩
  obtain ⟨α,_,hα⟩ := unit_limit (f := f) (fun n => hb _ _ fun A _ => (T n).F_bounds ht A)
  obtain ⟨β,_,hβ⟩ := unit_limit (f := k) (fun n => hb _ _ fun A hA => by
    obtain ⟨hl,hr⟩ := Table.head_sum hs (show #(H n) = s by simpa using (hp n).size) (hp n).inc hA
    exact ⟨hl,by linarith [((T n).F_bounds ht A).1]⟩)
  have hx : 0 < x (s+1) := by linarith [(phase_bounds ht).1]
  have hpos : x (s+1)*ε ≤ α := ge_of_tendsto hα <| Eventually.of_forall fun n =>
    (mul_le_mul_of_nonneg_left (ha n).le hx.le).trans (head_lower ht _ _ _)
  exact ⟨V,H,T,α,hp,h₁,h₂,hα,head_limit hs hp h₁ hα hβ ((mul_pos hx hε).trans_le hpos)⟩

end
end FixT
