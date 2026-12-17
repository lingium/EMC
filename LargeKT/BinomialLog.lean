module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Uniform local upper estimates for a binomial point probability. -/

@[expose] public section

open Real Filter Topology Set

namespace LargeKT.Bridge

noncomputable section

def logMain (x : ℝ) := x * log x - x + log x / 2 + log (2 * π) / 2

theorem log_factorial_upper {n : ℕ} (hn : 1 ≤ n) :
    log n.factorial ≤ logMain n + 1 / (12 * (n : ℝ)) := by
  let f := fun m => log (Stirling.stirlingSeq m) - 1 / (12 * (m : ℝ))
  have step (m : ℕ) (hm : 1 ≤ m) : f m ≤ f (m+1) := by
    have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h := Stirling.log_stirlingSeq_sdiff_le m
    have he : 1 / (12 * (m:ℝ) * (m+1)) = 1 / (12 * (m:ℝ)) - 1 / (12 * ((m:ℝ)+1)) := by
      field_simp
      ring
    rw [he] at h
    unfold f
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have mono : ∀ m ≥ n, f n ≤ f m := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m h ih => exact ih.trans (step m (hn.trans h))
  have hlim : Tendsto f atTop (𝓝 (log (√π))) := by
    have h0 : Tendsto (fun m : ℕ => 1/(12*(m:ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa [f] using (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).sub h0
  have h := ge_of_tendsto hlim ((eventually_ge_atTop n).mono mono)
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold f at h
  rw [Stirling.log_stirlingSeq_formula, log_mul (by norm_num) hp.ne',
    log_div hp.ne' (by positivity), log_exp, log_sqrt (by positivity)] at h
  rw [logMain, log_mul (by norm_num) Real.pi_pos.ne']
  linarith

private theorem entropy_lower {x m B : ℝ} (hx : 0 < x) (hm : 0 < m)
    (hmB : m ≤ B) (hxB : x ≤ B) :
    (x-m) + (x-m)^2 / (2*B) ≤ x * (log x - log m) := by
  let f := fun u => u * (log u - log m) - (u-m) - (u-m)^2/(2*B)
  have hp := hm.trans_le hmB
  have hder (u : ℝ) (hu : 0 < u) :
      HasDerivAt f (log u - log m - (u-m)/B) u := by
    have h := (((hasDerivAt_id' u).fun_mul ((Real.hasDerivAt_log hu.ne').sub_const (log m))).fun_sub
      ((hasDerivAt_id' u).sub_const m)).fun_sub
        ((((hasDerivAt_id' u).sub_const m).pow 2).div_const (2*B))
    convert h using 1
    field_simp
    ring
  have hmin : f m ≤ f x := by
    rcases le_total m x with h | h
    · have hd (u) (hu : u ∈ Icc m x) := hder u (hm.trans_le hu.1)
      have hmono : MonotoneOn f (Icc m x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
          (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        intro u hu
        have h' := (show u ∈ Icc m x from interior_subset hu)
        have hup := hm.trans_le h'.1
        rw [(hd u h').deriv]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm hup)
        rw [log_div hm.ne' hup.ne'] at hlog
        have haux := div_le_div_of_nonneg_left (sub_nonneg.mpr h'.1) hup (h'.2.trans hxB)
        rw [sub_div u m u, div_self hup.ne'] at haux
        linarith
      exact hmono ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    · have hd (u) (hu : u ∈ Icc x m) := hder u (hx.trans_le hu.1)
      have hmono : AntitoneOn f (Icc x m) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
          (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        intro u hu
        have h' := (show u ∈ Icc x m from interior_subset hu)
        have hup := hx.trans_le h'.1
        rw [(hd u h').deriv]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hup hm)
        rw [log_div hup.ne' hm.ne'] at hlog
        have haux := div_le_div_of_nonneg_left (sub_nonneg.mpr h'.2) hm hmB
        rw [sub_div m u m, div_self hm.ne', ← neg_sub u m, neg_div] at haux
        linarith
      exact hmono ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  simp only [f, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hmin
  linarith

private theorem one_side {x m W z : ℝ} (hm : 0 < m) (hw : 1 ≤ W)
    (hsm : 2*W ≤ m) (h : |x-m| ≤ W) (hz : |z-(x-m)| ≤ 1) :
    (x-m) + z^2 / (2*m) + (log m - log x)/2 ≤
      x * (log x - log m) + 3*W/m + W^3/(2*m^2) := by
  have h₁ := abs_le.mp h
  have h₂ := abs_le.mp hz
  have hx : 0 < x := by linarith
  have hw' : 0 < W := by linarith
  have hxm : x ≤ m + W := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos hm hx)
  rw [log_div hm.ne' hx.ne'] at hlog
  have hxl : (log m - log x)/2 ≤ W/m := by
    have h0 : m/x - 1 ≤ 2*W/m := by
      rw [div_sub_one hx.ne', div_le_div_iff₀ hx hm]
      nlinarith [mul_le_mul_of_nonneg_right (show m-x ≤ W by linarith) hm.le,
        mul_le_mul_of_nonneg_left (show m ≤ 2*x by linarith) hw'.le]
    rw [mul_div_assoc] at h0
    linarith
  have hz₀ : z^2 ≤ (x-m)^2 + 4*W := by
    have hz' : |z| ≤ |x-m| + 1 := by linarith [abs_sub_abs_le_abs_sub z (x-m)]
    have he := pow_le_pow_left₀ (abs_nonneg z) hz' 2
    rw [sq_abs] at he
    nlinarith [sq_abs (x-m)]
  have hz₁ : z^2/(2*m) ≤ (x-m)^2/(2*m) + 2*W/m :=
    (div_le_div_of_nonneg_right hz₀ (by positivity : 0 ≤ 2*m)).trans_eq (by ring)
  have hz₂ : (x-m)^2/(2*m) ≤ (x-m)^2/(2*(m+W)) + W^3/(2*m^2) := by
    have hd : (x-m)^2 ≤ W^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    field_simp
    linarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ m*W), pow_nonneg hw'.le 4]
  have h₃ := entropy_lower hx hm (by linarith) hxm
  simp only [div_eq_mul_inv] at hxl hz₁ hz₂ h₃ ⊢
  linarith

def localError (m W : ℝ) := 1/m + 6*W/m + W^3/m^2

theorem binomial_log {n c : ℕ} {p W z : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (hw : 1 ≤ W)
    (hm : 2*W ≤ n*p) (hc : |(c:ℝ) - n*p| ≤ W)
    (hz : |z - ((c:ℝ) - n*p)| ≤ 1) :
    log ((n.choose c : ℝ) * p^c * (1-p)^(n-c)) ≤
      -(log (2*π) + log (n*p*(1-p))) / 2 - z^2 / (2*(n*p*(1-p))) +
        localError (n*p) W := by
  let m := (n:ℝ)*p
  let v := (n:ℝ)*(1-p)
  have hp0 : 0 < 1-p := by linarith
  have hm0 : 0 < m := by unfold m; linarith
  have hmn : m ≤ v := by
    unfold m v
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hv0 := hm0.trans_le hmn
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_left hm0 hp.le
  have hmv : m + v = n := by unfold m v; ring
  have hc1 := abs_le.mp hc
  have hcn : (c:ℝ) < n := by unfold m at *; linarith
  have hcn' : c < n := by exact_mod_cast hcn
  have hcp : 0 < (c:ℝ) := by linarith
  let j := n-c
  have hjp : 0 < j := Nat.sub_pos_of_lt hcn'
  have hj : 0 < (j:ℝ) := Nat.cast_pos.mpr hjp
  have hnc : (c:ℝ) + j = n := by exact_mod_cast Nat.add_sub_of_le hcn'.le
  have hd : (j:ℝ)-v = -(c-m) := by linarith
  have h₁ := one_side hm0 hw hm hc hz
  have h₂ := one_side hv0 hw (hm.trans hmn) (x := j) (z := -z)
    (by rw [hd, abs_neg]; exact hc) (by rw [hd, show -z - -(c-m) = -(z-(c-m)) by ring, abs_neg]; exact hz)
  rw [neg_sq] at h₂
  have hlog := log_factorial_upper (n := n) (by omega)
  have hlog' : log ((n.choose c : ℝ)) = log n.factorial - log c.factorial - log j.factorial := by
    have he := congrArg (fun a : ℕ => log (a:ℝ)) (Nat.choose_mul_factorial_mul_factorial hcn'.le)
    have hpos := Nat.choose_pos hcn'.le
    simp only [Nat.cast_mul] at he
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at he
    unfold j
    linarith
  have hlo := Stirling.le_log_factorial_stirling (n := c) (Nat.cast_pos.mp hcp).ne'
  have hlo' := Stirling.le_log_factorial_stirling hjp.ne'
  have hpos := Nat.choose_pos hcn'.le
  have he : z^2/(2*m) + z^2/(2*v) = z^2/(2*(n*p*(1-p))) := by
    unfold m v
    field_simp
    ring
  have hmvlog : log (n*p*(1-p)) = log m + log v - log n := by
    rw [log_mul hm0.ne' hp0.ne', show v = _ from rfl, log_mul hn.ne' hp0.ne']
    ring
  have hlogm : log m = log n + log p := log_mul hn.ne' hp.ne'
  have hlogv : log v = log n + log (1-p) := log_mul hn.ne' hp0.ne'
  have h₃ := div_le_div_of_nonneg_left (by linarith : 0 ≤ 3*W) hm0 hmn
  have h₄ := div_le_div_of_nonneg_left (by positivity : 0 ≤ W^3)
    (by positivity : 0 < 2*m^2) (by gcongr : 2*m^2 ≤ 2*v^2)
  have h₅ : 1/(12*(n:ℝ)) ≤ 1/m := one_div_le_one_div_of_le hm0 (by linarith)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, hlog', hmvlog, ← he]
  unfold logMain at hlog
  unfold localError
  change log (n.factorial:ℝ) - log (c.factorial:ℝ) - log (j.factorial:ℝ) +
    c * log p + j * log (1-p) ≤ _
  simp only [hlogm, hlogv] at h₁ h₂ ⊢
  have hsum := congrArg (fun a : ℝ => a * log n) hnc
  have h6 : W^3/m^2 = W^3/(2*m^2) + W^3/(2*m^2) := by ring
  unfold m at h₁ h₃ h₄ h₅ h6 hmv
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ h₅ h6 hlog hlo hlo' ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h6,hlog,hlo,hlo',hsum,hnc,hmv]

end

end LargeKT.Bridge
