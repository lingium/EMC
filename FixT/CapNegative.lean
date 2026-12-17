module

public import FixT.Eta

/-! The marked-coordinate cap in Appendix B.2. -/

@[expose] public section
namespace FixT.Chain.Peak
noncomputable section

variable {s : ℕ} {b : Chain s} (k : Peak b)

theorem eta_budget (hs : 3 ≤ s) : (1+odds (s+1)*p s^2)*k.η ≤ b.a := by
  obtain ⟨h₁,_,h₂,_⟩ := k.bounds hs
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (probs hs).1.le]

theorem cap_negative (hs : 3 ≤ s) (hu : Upper s) (hm : 1/4 ≤ b.m) :
    (s = 3 → k.η < 32/100) ∧ (4 ≤ s → k.η < 3/10 ∧ b.a < 1/2) := by
  obtain ⟨ha,hb,_,_⟩ := k.bounds hs
  have hk : k.β ≤ x (s+1)*(1-b.a) := hb
  have hη : k.η ≤ b.a := by linarith only [ha,mul_nonneg (probs hs).1.le k.beta_nonneg]
  constructor
  · intro h
    subst s
    have hu' := (b.mass_small (by decide) (by decide)).2 rfl
    have hy : k.η ≤ 54/100 := by
      have hh := k.eta_budget hs
      norm_num [p,odds,x,q] at hh
      linarith
    by_contra! he
    have hl : b.ell ≤ 7/10 := by unfold ell; linarith
    exact he.not_gt (Cap.four_cap hu'.le k.beta_nonneg k.eta_nonneg hy hk ha (k.polynomial_le hs hu hm hl))
  · intro h
    have hy := k.eta_cap h hu
    have ht : b.a ≤ 8/10 := by have hh := b.uniform_mass hs hu; unfold ell at hh; linarith
    by_cases hl : b.ell ≤ 7/10
    · exact Cap.many_cap h ht k.beta_nonneg k.eta_nonneg hy.le hk ha
        (hm.trans_eq (k.identity hs)) (k.polynomial_le hs hu hm hl)
    unfold ell at hl
    constructor <;> linarith

end
end FixT.Chain.Peak
