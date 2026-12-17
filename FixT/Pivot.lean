module

public import FixT.CenterLimit

/-! Select a pivot only if the largest positive tail slope has a nonzero limit. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section

theorem positive_full {V : Edge} {s i : ℕ} {T : Table} (hs : 3 ≤ s)
    (ht : Standard (s+1) V T) (hi : i ∈ V) (hp : 0 < T.full s V i) : T.Up V i := by
  rcases ht.unate i hi with hu | hd
  · exact hu
  have h := hd.weight (by omega : 3 ≤ s+1) (odds (s+1))
  obtain ⟨hb,he⟩ := T.section_probs hs V i
  unfold Table.full at hp
  linarith only [h,hp,hb.1,mul_nonneg (odds_pos (show 3 ≤ s+1 by omega)).le he.1]

namespace Chain
variable {s : ℕ} {b : Chain s} {H : ℕ → Edge}

def PivotControl (b : Chain s) (H : ℕ → Edge) (e : ℕ → ℝ) :=
  ∀ᶠ n in along, ∀ i ∈ b.V n \ H n, e n < b.fullSlope n i →
    (∀ j ∈ H n, b.fullSlope n i ≤ b.fullSlope n j) ∧
    ((b.T n).pin i).value (s+1) (pinned (b.V n) (H n) i) ≤ x (s+1)+e n

theorem pivot_choices (b : Chain s) (H : ℕ → Edge) (n : ℕ) :
    ∃ (v : ℝ) (i : ℕ), 0 ≤ v ∧ (∀ j ∈ b.V n \ H n, b.fullSlope n j ≤ v) ∧
      (0 < v → i ∈ b.V n \ H n ∧ b.fullSlope n i = v) := by
  by_cases h : (b.V n \ H n).Nonempty
  · obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' h (b.fullSlope n)
    let a := (b.V n \ H n).sup' h (b.fullSlope n)
    refine ⟨max 0 a,i,le_max_left ..,fun j hj => (le_sup' (b.fullSlope n) hj).trans
      (le_max_right ..),?_⟩
    intro hp
    exact ⟨hi,he.symm.trans (max_eq_right (lt_of_not_ge fun h =>
      hp.not_ge (max_le le_rfl h)).le).symm⟩
  exact ⟨0,0,le_rfl,fun j hj => (h ⟨j,hj⟩).elim,fun h => (lt_irrefl _ h).elim⟩

theorem choose_heads (hs : 3 ≤ s) (h : b.Initial H) {α : ℝ}
    (hm : Converges (b.headMass H) α) (hα : 4*p (s+1)/7 ≤ α)
    {e : ℕ → ℝ} (he : Converges e 0) (hc : b.PivotControl H e) :
    Nonempty b.Heads := by
  choose v i hv hmax hit using b.pivot_choices H
  have hp := (LogComparison.group_pos hs).2
  obtain ⟨θ,hθ,ht⟩ := bounded_limit (f := v) (a := 0) (b := 1/baseMass s)
    (Eventually.of_forall fun n => by
      refine ⟨hv n,?_⟩
      rcases (hv n).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      have hi := hit n h0
      rw [← hi.2]
      exact Table.full_range hs (mem_sdiff.mp hi.1).1 _)
  have hpos (hθ : 0 < θ) : ∀ᶠ n in along, i n ∈ b.V n \ H n ∧ b.fullSlope n (i n) = v n ∧
      0 < v n ∧ e n < v n := by
    filter_upwards [ht.eventually_const_lt hθ,he.eventually_lt ht hθ] with n hn hn'
    exact ⟨(hit n hn).1,(hit n hn).2,hn,hn'⟩
  refine ⟨⟨H,i,α,θ,h.sub,h.size,h.inc,hθ.1,
    fun h₀ => (hpos h₀).mono fun _ hx => hx.1,?_,?_,hm,hα,?_,?_,?_⟩⟩
  · intro h₀
    filter_upwards [hpos h₀] with n hn
    exact positive_full hs (b.standard n) (mem_sdiff.mp hn.1).1 (hn.2.2.1.trans_eq hn.2.1.symm)
  · intro h₀
    filter_upwards [hpos h₀,hc] with n hn hb
    exact (hb _ hn.1 (hn.2.2.2.trans_eq hn.2.1.symm)).1
  · intro h₀
    exact ht.congr' ((hpos h₀).mono fun n hn => hn.2.1.symm)
  · rcases hθ.1.eq_or_lt with heq | h₀
    · rw [← heq]; linarith [(phase_bounds (show 3 ≤ s+1 by omega)).1]
    have hlim := le_of_tendsto_of_tendsto (b.value.add (ht.const_mul (baseMass s)))
      (((he.const_add (x (s+1))).const_mul (baseMass s)).const_add (x (s+1))) (by
        filter_upwards [hpos h₀,hc,h.sub,h.size] with n hn hb hh hsize
        obtain ⟨hiv,hiH⟩ := mem_sdiff.mp hn.1
        rw [← hn.2.1]
        exact (pin_bound hs hh hsize hiv hiH (b.T n)).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hb _ hn.1 (hn.2.2.2.trans_eq hn.2.1.symm)).2 hp.le)))
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hlim]
  · intro ε hε
    filter_upwards [ht.eventually_lt_const (show θ < θ+ε by linarith)] with n hn
    exact fun j hj => (hmax n j hj).trans hn.le

theorem protected_heads (hs : 3 ≤ s) (hu : Upper (s+1))
    (ht : ∀ n, Protected (s+1) (b.V n) (H n) (b.T n))
    {α : ℝ} (hm : Converges (b.headMass H) α) (hα : 4*p (s+1)/7 ≤ α) :
    Nonempty b.Heads := by
  have hh (n) : #(H n) = s := by simpa using (ht n).size
  apply choose_heads hs ⟨Eventually.of_forall (fun n => (ht n).sub),Eventually.of_forall hh,
    Eventually.of_forall (fun n => (ht n).inc)⟩ hm hα (tendsto_const_nhds (x := (0:ℝ)))
  refine Eventually.of_forall fun n i hi _ => ?_
  obtain ⟨hv,hi'⟩ := mem_sdiff.mp hi
  refine ⟨fun j hj => singleton_compare hs ((ht n).sub hj) hv (ne_of_mem_of_not_mem hj hi')
    ((ht n).headB j hj i hv hi') ((ht n).headK j hj i hv hi'),?_⟩
  rw [add_zero]
  exact hu _ _ (pin_legal (ht n).legal (ht n).sub (hh n) (ht n).headB (ht n).headK hv hi')
    (Table.pin_nested hv (ht n).nested _)

end Chain
end
end FixT
