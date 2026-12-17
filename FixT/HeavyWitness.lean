module

public import FixT.LastPoint
public import FixT.HeavyValid
public import FixT.Trunc

/-! Both branches of failure reduce to the heavy case. The first branch
also permits simultaneous selection of a maximal decreasing point. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {s : ℕ} {b : Chain s}

theorem choose_ordered (hs : 3 ≤ s) (h : ¬Upper (s+1)) :
    ∃ e : Extremal (s+1), ∃ H : ℕ → Edge,
      (∀ n, TopPoints s (e.ground n) (H n) (e.original n)) ∧
      ∀ n, LastPoint (e.V n) (e.T n) := by
  obtain ⟨e⟩ := choose_extremal (by omega) h
  choose T H ho hr hh hd using fun n => sort_both (e.opt n)
  have hx (n) : odds (s+1) < ratio (s+1) (e.ground n) (T n) := by rw [hr];exact e.exceeds n
  exact ⟨⟨e.ground,T,e.aux,e.event,ho,hx,e.disjoint,e.trigger,
    e.optimal.congr' (Eventually.of_forall fun n => (hr n).symm),e.adjusted⟩,H,hh,
    fun n => (hd n).gate (e.disjoint n) (e.trigger n).1⟩

theorem Chain.Peak.mass (k : b.Peak) (hs : 3 ≤ s) (_hu : Upper s) : p s*b.m ≤ b.a := by
  have h₁ : p s*odds s ≤ 1 := by
    have h := odds_bound hs
    nlinarith [(probs hs).1,odds_gt_one hs]
  rw [k.identity hs]
  linarith only [(k.bounds hs).1,mul_le_mul_of_nonneg_right h₁ k.eta_nonneg]

theorem Chain.heavy_forced (b : Chain s) (hs : 3 ≤ s) (hu : Upper s)
    (hH : b.Heads) (hm : b.MergeSmall) : 1/4 ≤ b.m := by
  by_contra! h
  exact b.trunc_exclude hs hu hH hm (b.light_case hs hu h.le) h

theorem stable_step (hs : 3 ≤ s) (hu : Upper s) (ht : Upper (s+1)) : Stable (s+1) := by
  by_contra hf
  obtain ⟨V,H,T,α,hp,hv,hm,hl,ha⟩ := star_sequence hs ht hf
  have he := (hv.const_sub (x (s+1))).div_const (1-x (s+1))
  rw [sub_self,zero_div] at he
  let c : Chain s := ⟨V,T,0,_,fun n => (hp n).toStandard,hv,hm,zero_lt_one,
    fun n => deletion_bound hs ht (hp n).toStandard,he⟩
  obtain ⟨hH⟩ := Chain.protected_heads (b := c) hs ht hp hl ha
  have hh := c.heavy_forced hs hu hH (fun _ h => c.merge_of_upper hs hu ht (by norm_num) _ h)
  obtain ⟨k⟩ := Chain.has_peak hs (show 0 < c.m by linarith)
  have h₀ : p s*c.m ≤ 0 := k.mass hs hu
  exact h₀.not_gt (mul_pos (probs hs).1 (by linarith))

structure HeavyCase (s : ℕ) (b : Chain s) : Prop where
  mass : 1/4 ≤ b.m
  merged : b.Merged
  ordered : ∀ n, LastPoint (b.V n) (b.T n)

theorem heavy_witness (hs : 3 ≤ s) (hu : Upper s) (h : ¬Upper (s+1)) :
    ∃ b : Chain s, HeavyCase s b := by
  obtain ⟨e,J,hJ,hl⟩ := choose_ordered hs h
  obtain ⟨a,ha,ha',hv,hm⟩ := e.limits hs h
  let b : Chain s := ⟨e.V,e.T,a,_,e.standard,hv,hm,ha',e.delete_control hs h,e.delete_zero hs h hv⟩
  obtain ⟨hH⟩ := gated_heads (b := b) hs h e hJ rfl rfl ha
  have hsel : b.Selected := .inl ⟨h,ha,e,rfl,rfl⟩
  exact ⟨b,b.heavy_forced hs hu hH (hsel.merge_small hs hu),hsel.merged hs hu,hl⟩

theorem HeavyCase.peak (h : HeavyCase s b) (hs : 3 ≤ s) :
    ∃ k : b.Peak, ∀ {i : ℕ → ℕ}, Falling b i → ∀ᶠ n in along,
      (b.T n).Down (b.V n) (i n) →
      (b.T n).eta (s+1) (b.V n) (i n) ≤ (b.T n).eta (s+1) (b.V n) (k.idx n) := by
  classical
  let P := fun n j => j ∈ b.V n ∧ (b.T n).Down (b.V n) j ∧
    b.peakAt n = (b.T n).downSize s (b.V n) j ∧ ∀ i ∈ b.V n, (b.T n).Down (b.V n) i →
      (b.T n).eta (s+1) (b.V n) i ≤ (b.T n).eta (s+1) (b.V n) j
  let j := fun n => if hn : ∃ i, P n i then hn.choose else 0
  have hj : ∀ᶠ n in along, P n (j n) := by
    filter_upwards [(b.peak_limit hs).1.eventually_const_lt (by linarith [h.mass] : 0 < b.m)] with n hn
    have he : ∃ i, P n i := last_peak hs (h.ordered n) hn
    unfold j
    rw [dite_eq_left he]
    exact he.choose_spec
  obtain ⟨β,hb,h₁⟩ := unit_limit (f := fun n => (b.T n).beta (s+1) (b.V n) (j n))
    (fun n => ((b.T n).section_probs hs _ _).1)
  obtain ⟨η,he,h₂⟩ := unit_limit (f := fun n => (b.T n).eta (s+1) (b.V n) (j n))
    (fun n => ((b.T n).section_probs hs _ _).2)
  exact ⟨⟨j,β,η,hj.mono (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩),h₁,h₂,hb.1,he.1⟩,
    fun k => (hj.and k.neg).mono fun _ hx => hx.1.2.2.2 _ hx.2.1⟩

end
end FixT
