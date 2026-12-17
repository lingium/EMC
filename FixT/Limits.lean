module

public import FixT.HeadGap
public import FixT.MassGap
public import FixT.Ratio

/-! For varying finite grounds all scalar limits use one ultrafilter refining
the sequence tail. This avoids passing each estimate through successive subsequences. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

abbrev along : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
abbrev Converges (f : ℕ → ℝ) (x : ℝ) := Tendsto f along (𝓝 x)

theorem bounded_limit {f : ℕ → ℝ} {a b : ℝ} (hb : ∀ᶠ n in along, f n ∈ Set.Icc a b) :
    ∃ r ∈ Set.Icc a b, Converges f r := by
  obtain ⟨r,hr,h⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (Ultrafilter.map f (Ultrafilter.of atTop)) (Ultrafilter.mem_map.mpr hb)
  rw [Ultrafilter.coe_map] at h
  exact ⟨r,hr,h⟩

theorem unit_limit {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, Converges f r := bounded_limit (Eventually.of_forall h)

theorem accuracy : Converges (fun n => 1 / ((n:ℝ)+1)) 0 :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop)

variable {s t : ℕ} {V H : ℕ → Edge} {T : ℕ → Table} {ℓ a α β : ℝ}

theorem head_limit (hs : 3 ≤ s) (hp : ∀ n, Protected (s+1) (V n) (H n) (T n))
    (hv : Converges (fun n => (T n).value (s+1) (V n)) (x (s+1)))
    (hf : Converges (fun n => bern (p (s+1)) (V n \ H n) ((T n).F (s+1))) α)
    (hh : Converges (fun n => bern (p (s+1)) (V n \ H n) ((T n).headMiss s (H n))) β)
    (hα : 0 < α) : 4*p (s+1)/7 ≤ α := by
  have hb := le_of_tendsto_of_tendsto hv
    (((hf.sub hh).const_mul (baseMass s)).const_add (x (s+1)))
    (Eventually.of_forall fun n => Table.head_budget hs (hp n).sub
      (by simpa using (hp n).size) (T n))
  have hb' : β ≤ α := by
    apply (mul_le_mul_iff_right₀ (LogComparison.group_pos hs).2).mp
    linarith only [hb]
  apply head_gap_scalar hs hα hb'
  exact le_of_tendsto_of_tendsto ((hf.const_mul (p s)).div_const (1+3*p s/2))
    ((hf.mul hh).add (((hf.add hh).mul ((hf.const_sub 1).sub hh)).const_mul (p s/6)))
    (Eventually.of_forall fun n => head_criterion hs (hp n))

theorem level_limits (hv : Converges (fun n => (T n).value t (V n)) (x t))
    (hm : Converges (fun n => prob t (V n) (T n).B - prob t (V n) (T n).K) a) :
    Converges (fun n => prob t (V n) (T n).K) (x t*(1-a)) ∧
    Converges (fun n => prob t (V n) (T n).zero) ((1-x t)*(1-a)) := by
  have hk := hv.sub (hm.const_mul (x t))
  simp only [Table.value,add_sub_cancel_right] at hk
  rw [show x t-x t*a = x t*(1-a) by ring] at hk
  refine ⟨hk,?_⟩
  have hd := (hm.add hk).const_sub 1
  simp only [sub_add_cancel] at hd
  rw [show 1-(a+x t*(1-a)) = (1-x t)*(1-a) by ring] at hd
  simpa only [Table.zero_mass] using hd

theorem endpoint_mass_limit (hs : 3 ≤ s)
    (h : ∀ n, Standard (s+1) (V n) (T n))
    (hv : Converges (fun n => (T n).value (s+1) (V n)) (x (s+1)))
    (hm : Converges (fun n => prob (s+1) (V n) (T n).B - prob (s+1) (V n) (T n).K) a)
    (ha : a < 1) :
    if s ≤ 7 then threshold s < 1-a else 7/5 * p s < 1-a := by
  obtain ⟨hk,hd⟩ := level_limits hv hm
  rw [show 1-x (s+1) = baseMass s by simp [x,baseMass]] at hd
  apply mass_gap hs (sub_pos.mpr ha)
  exact le_of_tendsto_of_tendsto ((hk.const_mul (p s)).div_const (1+3*p s/2))
    ((hk.mul hd).add (((hk.add hd).mul ((hk.const_sub 1).sub hd)).const_mul (p s/6)))
    (Eventually.of_forall fun n => (h n).legal.failure_mass hs (h n).nested)

theorem optima_sequence (ht : 3 ≤ t) (h : ¬ Upper t) :
    ∃ V : ℕ → Edge, ∃ T : ℕ → Table,
      (∀ n, Optimum t (V n) (T n) ∧ odds t < ratio t (V n) (T n)) ∧
      Converges (fun n => ratio t (V n) (T n)) (bestRatio t) := by
  choose V T hh using fun n : ℕ => near_optimum ht h (1/((n:ℝ)+1)) (by positivity)
  refine ⟨V,T,fun n => ⟨(hh n).1,(hh n).2.1⟩,?_⟩
  have hl := accuracy.const_sub (bestRatio t)
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (hh n).2.2.1.le) (fun n => (hh n).2.2.2)

end
end FixT
