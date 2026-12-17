module

public import FixT.DeleteLimit
public import FixT.ShiftVariance

/-! A common family of finite inequalities for both kinds of counterexample. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

structure Chain (s : ℕ) where
  V : ℕ → Edge
  T : ℕ → Table
  a : ℝ
  error : ℕ → ℝ
  standard : ∀ n, Standard (s+1) (V n) (T n)
  value : Converges (fun n => (T n).value (s+1) (V n)) (x (s+1))
  middle : Converges (fun n => prob (s+1) (V n) (T n).B - prob (s+1) (V n) (T n).K) a
  mass : a < 1
  delete : ∀ n, DeleteControl s (V n) (T n) (error n)
  vanishes : Converges error 0

def Chain.Selected {s : ℕ} (b : Chain s) : Prop :=
  (¬Upper (s+1) ∧ 0 < b.a ∧ ∃ e : Extremal (s+1), b.V = e.V ∧ b.T = e.T) ∨
  (Upper (s+1) ∧ b.a = 0 ∧ ∃ H : ℕ → Edge, ∃ α : ℝ, 4*p (s+1)/7 ≤ α ∧
    (∀ n, Protected (s+1) (b.V n) (H n) (b.T n)) ∧
    Converges (fun n => bern (p (s+1)) (b.V n \ H n) ((b.T n).F (s+1))) α)

variable {s : ℕ}

theorem chain_of_failure (hs : 3 ≤ s) (hf : ¬ (Upper (s+1) ∧ Stable (s+1))) :
    ∃ b : Chain s, b.Selected := by
  by_cases h : Upper (s+1)
  · obtain ⟨V,H,T,α,hp,hv,hm,hl,ha⟩ := star_sequence hs h (fun he => hf ⟨h,he⟩)
    have hu := ((hv.const_sub (x (s+1))).div_const (1-x (s+1)))
    rw [sub_self,zero_div] at hu
    exact ⟨⟨V,T,0,_,fun n => (hp n).toStandard,hv,hm,zero_lt_one,
      fun n => deletion_bound hs h (hp n).toStandard,hu⟩,.inr ⟨h,rfl,H,α,ha,hp,hl⟩⟩
  obtain ⟨e⟩ := choose_extremal (by omega) h
  obtain ⟨a,ha,ha',hv,hm⟩ := e.limits hs h
  exact ⟨⟨e.V,e.T,a,_,e.standard,hv,hm,ha',e.delete_control hs h,e.delete_zero hs h hv⟩,
    .inl ⟨h,ha,e,rfl,rfl⟩⟩

def secondParam (s : ℕ) := x (s+1)+baseMass s*odds s^2

namespace Chain

variable (b : Chain s)

def ell := 1-b.a

theorem a_nonneg (hs : 3 ≤ s) : 0 ≤ b.a := by
  exact ge_of_tendsto b.middle <| Eventually.of_forall fun n =>
    sub_nonneg.mpr (prob_mono (by omega) (b.standard n).nested)

theorem ell_pos : 0 < b.ell := sub_pos.mpr b.mass

theorem lower_mass (hs : 3 ≤ s) :
    if s ≤ 7 then threshold s < b.ell else 7/5*p s < b.ell :=
  endpoint_mass_limit hs b.standard b.value b.middle b.mass

theorem mass_small (hs : 3 ≤ s) (hu : s ≤ 7) :
    b.a < 8/10 ∧ (s = 3 → b.a < 62/100) := by
  have h := b.lower_mass hs
  rw [ite_eq_left hu,ell] at h
  interval_cases s <;> norm_num [threshold] at h ⊢ <;> try constructor
  all_goals linarith

theorem levels :
    Converges (fun n => prob (s+1) (b.V n) (b.T n).K) (x (s+1)*b.ell) ∧
    Converges (fun n => prob (s+1) (b.V n) (b.T n).zero) (baseMass s*b.ell) := by
  have hh := level_limits b.value b.middle
  simpa only [ell,show 1-x (s+1) = baseMass s by simp [baseMass,x]] using hh

theorem mean_limit (hs : 3 ≤ s) :
    Converges (fun n => (b.T n).meanJ s (b.V n)) (p s*rho s*b.ell) := by
  have hh := ((b.levels.1.add b.levels.2).const_mul (p s*rho s)).add
    ((b.value.sub_const (x (s+1))).const_mul (1+odds s))
  rw [sub_self,mul_zero,add_zero,← add_mul,show x (s+1)+baseMass s = 1 by simp [x,baseMass],one_mul] at hh
  exact hh.congr' (Eventually.of_forall fun n => ((b.T n).normalize_J hs (b.V n)).symm)

theorem second_limit :
    Converges (fun n => (b.T n).secondMoment s (b.V n)) (secondParam s*b.ell) := by
  have hh := ((b.levels.1.add b.levels.2).const_mul (secondParam s)).add
    ((b.value.sub_const (x (s+1))).const_mul (1-odds s^2))
  rw [sub_self,mul_zero,add_zero,← add_mul,show x (s+1)+baseMass s = 1 by simp [x,baseMass],one_mul] at hh
  exact hh.congr' (Eventually.of_forall fun n => (Table.normalize_second (b.standard n).nested s).symm)

def v := along.limUnder (fun n => (b.T n).linearEnergy s (b.V n))

theorem v_limit (hs : 3 ≤ s) :
    Converges (fun n => (b.T n).linearEnergy s (b.V n)) b.v := by
  have hm := b.second_limit.eventually_lt_const (show secondParam s*b.ell < secondParam s*b.ell + 1 by linarith)
  obtain ⟨r,_,hr⟩ := bounded_limit (a := 0) (b := secondParam s*b.ell+1)
    (f := fun n => (b.T n).linearEnergy s (b.V n)) (hm.mono fun n hn =>
      ⟨((b.T n).energy_bound hs _).1,((b.T n).energy_bound hs _).2.trans hn.le⟩)
  rwa [v,hr.limUnder_eq]

theorem v_range (hs : 3 ≤ s) : 0 ≤ b.v ∧ b.v ≤ secondParam s*b.ell :=
  ⟨ge_of_tendsto (b.v_limit hs) (Eventually.of_forall fun n => ((b.T n).energy_bound hs _).1),
    le_of_tendsto_of_tendsto (b.v_limit hs) b.second_limit
      (Eventually.of_forall fun n => ((b.T n).energy_bound hs _).2)⟩

end Chain
end
end FixT
