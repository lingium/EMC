module

public import FixT.LightCombine

/-! In the light case the middle level has mass less than one tenth. -/

@[expose] public section
namespace FixT.Light
noncomputable section
variable {s : ℕ} {b : Chain s}

theorem id_input (hs : 3 ≤ s) : (input s).ρ = rho s ∧ (input s).ε = p s*rho s ∧
    (input s).x = x (s+1) ∧ secondParam s ≤ (input s).V := by
  have hh : (input s).ρ = rho s := mul_div_cancel₀ _ (probs hs).1.ne'
  have he : (input s).ε = p s*rho s := by rw [Data.ε,hh];rfl
  refine ⟨hh,he,by simp [Data.x,input,x,baseMass],?_⟩
  rw [Data.V,he]
  split
  · exact (C_param hs).1.le
  exact second_le hs

theorem remainder_nonneg (hs : 3 ≤ s) (b : Chain s) :
    0 ≤ (input s).surplus b.a b.w (secondParam s) := by
  let W := input s
  have h := good hs
  have hv : 0 ≤ W.V-secondParam s := sub_nonneg.mpr (id_input hs).2.2.2
  have he : 0 ≤ W.ε := (mul_pos (probs hs).1 (rho_pos hs)).le.trans (id_input hs).2.1.ge
  have hk : 0 ≤ W.κ := by unfold Data.κ; positivity
  have hl : 0 < 1-b.a := b.ell_pos
  have hg : 0 < W.g := h.g_pos
  have ho : 0 ≤ W.O := h.O_nonneg
  change 0 ≤ W.surplus b.a b.w (secondParam s)
  dsimp only [Data.surplus]
  positivity

theorem total_nonneg (hs : 3 ≤ s) (hu : Upper s) (ha : 1/10 ≤ b.a) (hm : b.m ≤ 1/4) :
    0 ≤ (input s).total b.a b.w b.negEnergy (secondParam s) := by
  let W := input s
  have h := W.params.plain_limit hs hu (good hs).valid rfl rfl (local_limit hs hu ha hm)
    (shift_limit hs b) (cost_limit hs hu ha)
  apply h.trans_eq
  unfold Quartic.Params.atLimit allowance expense Data.total
  dsimp only
  rw [show b.w*(1-b.a) = b.v from b.w_eq,(id_input hs).2.1,(id_input hs).2.2.1]
  unfold W
  simp only [Chain.ell,input]

end
end FixT.Light

namespace FixT.Chain
open Light

theorem light_case {s : ℕ} (b : Chain s) (hs : 3 ≤ s) (hu : Upper s) (hm : b.m ≤ 1/4) :
    b.a < 1/10 := by
  by_contra! ha
  have hc := good hs
  have hupper : b.a ≤ (input s).ah := by
    rcases hs.eq_or_lt with h | h
    · subst s;exact ((b.mass_small (by decide) (by decide)).2 rfl).le.trans (by norm_num [Data.ah,input])
    have hl := b.uniform_mass hs hu
    rw [Data.ah,show (input s).small = false by simp [input,show s ≠ 3 by omega]]
    simp only [Bool.false_eq_true,ite_false]
    unfold ell at hl
    linarith
  have hw : 0 ≤ b.w := div_nonneg (b.v_range hs).1 b.ell_pos.le
  have hw' : b.w ≤ (input s).V :=
    ((div_le_iff₀ b.ell_pos).mpr (b.v_range hs).2).trans (id_input hs).2.2.2
  have h₀ := hc.negative ha hupper hw hw'
  have h₁ := add_nonneg (total_nonneg hs hu ha hm) (remainder_nonneg hs b)
  rw [Data.cancellation _ hc] at h₁
  have ht := mul_neg_of_pos_of_neg (sub_pos.mpr b.mass) h₀
  rw [mul_add,mul_div_cancel₀ _ (sub_pos.mpr b.mass).ne'] at ht
  exact ht.not_ge h₁

end FixT.Chain
