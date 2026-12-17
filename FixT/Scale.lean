module

public import FixT.Critical
public import Mathlib.Analysis.Real.Sqrt

/-!
# Two scales for the prefix comparison

Choose m with m²⁴ ≤ n < (m+1)²⁴. The ranks differ by at most m¹³
outside a small exceptional set. Blocks of sizes m¹⁰ and m¹⁸ provide
buffers of m⁴ and m⁸, respectively. Every error is Oₜ(1/m).
-/

@[expose] public section

open Filter

namespace FixT

private theorem power_bracket {n M : ℕ} (hM : 1 ≤ M) (hn : M^24 ≤ n) :
    ∃ m : ℕ, M ≤ m ∧ m^24 ≤ n ∧ n ≤ (2*m)^24 := by
  have hex : ∃ x : ℕ, n < x^24 :=
    ⟨n+1, (Nat.lt_succ_self n).trans_le (Nat.le_self_pow (by decide : 24 ≠ 0) _)⟩
  let x := Nat.find hex
  have hx : n < x^24 := Nat.find_spec hex
  have hm : M < x := lt_of_not_ge fun h => hx.not_ge ((Nat.pow_le_pow_left h 24).trans hn)
  refine ⟨x-1, by omega, le_of_not_gt (Nat.find_min hex (show x-1 < x by omega)), ?_⟩
  exact hx.le.trans (Nat.pow_le_pow_left (by omega) _)

private theorem buffer_errors {n m : ℝ} (t : ℝ)
    (hm : 1 ≤ m) (hn : m^24 ≤ n) (hu : n ≤ (2*m)^24) :
    (16*t*m^4 / Real.sqrt (m^10) + 16*t*m^8 / Real.sqrt (m^18) +
      (4*m^13/n*m^10 + 16*(m^13/n*m^18)/(m^4)^2 + 8*m^13/(m^8)^2)) +
        4*n/(m^13)^2 ≤ (32*t + 28 + 4*2^24) / m := by
  have hp : 0 < m := by linarith
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h₁ : 16*t*m^4 / Real.sqrt (m^10) = 16*t/m := by
    rw [show m^10 = (m^5)^2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  have h₂ : 16*t*m^8 / Real.sqrt (m^18) = 16*t/m := by
    rw [show m^18 = (m^9)^2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  have h₃ : 4*m^13/n*m^10 ≤ 4/m := by
    calc
      _ ≤ 4*m^13/m^24*m^10 := by gcongr
      _ = _ := by field_simp
  have h₄ : 16*(m^13/n*m^18)/(m^4)^2 ≤ 16/m := by
    calc
      _ ≤ 16*(m^13/m^24*m^18)/(m^4)^2 := by gcongr
      _ = _ := by field_simp
  have h₅ : 8*m^13/(m^8)^2 ≤ 8/m := by
    calc
      _ = 8/m^3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hp (le_self_pow₀ hm (by decide))
  have h₆ : 4*n/(m^13)^2 ≤ 4*2^24/m := by
    calc
      _ ≤ 4*(2*m)^24/(m^13)^2 := by gcongr
      _ = 4*2^24/m^2 := by rw [mul_pow]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hp (le_self_pow₀ hm (by decide))
  rw [h₁, h₂]
  exact (add_le_add (add_le_add le_rfl (add_le_add (add_le_add h₃ h₄) h₅)) h₆).trans_eq
    (by ring)

/-- The two block sizes, their displacement thresholds, and the rank cutoff
can be chosen simultaneously for every sufficiently large k. -/
theorem scales {t d : ℕ} (ht : 3 ≤ t) (hd : 1 ≤ d) (hu : d ≤ t-1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ a b u v B : ℕ, let n := ground t d k
      2 ≤ k ∧ 2*k ≤ n ∧ n ≤ 2*t*k ∧ t ≤ a ∧ a ≤ b ∧ 4*b ≤ n ∧
      1 ≤ u ∧ 1 ≤ v ∧ 2*t ≤ B ∧ 2*B ≤ n ∧
      (16*(t:ℝ)*u/Real.sqrt a + 16*(t:ℝ)*v/Real.sqrt b +
        (4*(B:ℝ)/n*a + 16*((B:ℝ)/n*b)/u^2 + 8*(B:ℝ)/v^2)) + 4*(n:ℝ)/B^2 ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((32*(t : ℝ) + 28 + 4*2^24) / ε)
  let M := max (2*t) N
  have hMt : 2*t ≤ M := le_max_left _ _
  have hMN : N ≤ M := le_max_right _ _
  filter_upwards [eventually_ge_atTop (M^24)] with k hk
  let n := ground t d k
  have hkn : k ≤ n := ground_rank ht hd k
  have hk' : 2 ≤ k := by
    have := Nat.le_self_pow (by decide : 24 ≠ 0) M
    omega
  have hl : 2*k ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left k (by omega : 2 ≤ t)).trans (ground_ge ht hd k)
  have hr : n ≤ 2*t*k := by
    have h := Nat.le_mul_of_pos_left t (show 0 < k by omega)
    rw [Nat.mul_assoc, Nat.mul_comm t k]
    unfold n ground
    omega
  obtain ⟨m, hm, hlo, hhi⟩ := power_bracket (by omega : 1 ≤ M) (hk.trans hkn)
  have hm' : 1 ≤ m := by omega
  have ha : t ≤ m^10 := (show t ≤ m by omega).trans (Nat.le_self_pow (by decide) _)
  have hab : m^10 ≤ m^18 := Nat.pow_le_pow_right hm' (by decide)
  have hb : 4*m^18 ≤ n := by
    calc
      _ ≤ m*m^18 := Nat.mul_le_mul_right _ (by omega)
      _ = m^19 := by rw [pow_succ m 18, Nat.mul_comm]
      _ ≤ m^24 := Nat.pow_le_pow_right hm' (by decide)
      _ ≤ n := hlo
  have hB : 2*t ≤ m^13 := (show 2*t ≤ m by omega).trans (Nat.le_self_pow (by decide) _)
  have hB' : 2*m^13 ≤ n := by
    have h := Nat.pow_le_pow_right hm' (by decide : 13 ≤ 18)
    omega
  refine ⟨m^10, m^18, m^4, m^8, m^13, hk', hl, hr, ha, hab, hb,
    Nat.one_le_pow _ _ hm', Nat.one_le_pow _ _ hm', hB, hB', ?_⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm'
  simp only [Nat.cast_pow]
  apply (buffer_errors (t : ℝ) hmR (by exact_mod_cast hlo : (m:ℝ)^24 ≤ n)
    (by exact_mod_cast hhi)).trans
  rw [div_le_iff₀ (by linarith : 0 < (m : ℝ)), mul_comm ε]
  exact (div_le_iff₀ hε).mp (hN.le.trans (Nat.cast_le.mpr (hMN.trans hm)))

end FixT
