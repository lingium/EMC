module

public import FixT.LogCertificates
public import FixT.Upgrade
public import FixT.Bernstein

/-! Uniform numerical bounds in the induction step. Here s = t - 1. -/

@[expose] public section
open Real Set
namespace FixT
noncomputable section
def baseMass (s : ℕ) := q (s+1)^s
def rho (s : ℕ) := (1 - baseMass s * (1 + odds s)) / p s

namespace LogComparison
variable {s : ℕ}

theorem parameter_identities (hs : 3 ≤ s) :
    1 + odds s = ((1-p s)^(s-1))⁻¹ ∧ baseMass s = ((1+p s)^s)⁻¹ := by
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hq : 0 < q s^(s-1) := pow_pos (probs hs).2.1 _
  constructor
  · rw [odds,x,sub_sub_cancel,show 1-p s = q s by linarith [(probs hs).2.2]]
    field_simp
    ring
  · rw [baseMass,← inv_pow]
    congr 1
    rw [q,p,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp

theorem group_pos (hs : 3 ≤ s) : 0 < 1 + odds s ∧ 0 < baseMass s := by
  rw [(parameter_identities hs).1,(parameter_identities hs).2]
  obtain ⟨hp,hq,hpq⟩ := probs hs
  have : 0 < 1-p s := by linarith
  constructor <;> positivity

theorem gap_identity (hs : 3 ≤ s) (P : Approx) (a b : ℝ) :
    P.gap a b (p s) = p s *
      (a*log (1+odds s) + b*log (baseMass s) - (a-b+log (P.val (p s)))) := by
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  rw [Approx.gap, (parameter_identities hs).1,(parameter_identities hs).2,
    log_inv,log_inv,log_pow,log_pow,Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have he : p s * (s:ℝ) = 1 := by rw [p,one_div,inv_mul_cancel₀ hs'.ne']
  linear_combination (a * log (1-p s) + b * log (1+p s)) * he

theorem compare_log {c d : ℝ} (hz : 0 < c) (hd : 0 < d) {a : ℝ}
    (h : a + log c ≤ log d) : exp a * c ≤ d := by
  rw [← exp_log hz,← exp_add]
  exact (exp_le_exp.mpr h).trans_eq (exp_log hd)

theorem compare_log' {c d : ℝ} (hz : 0 < c) (hd : 0 < d) {a : ℝ}
    (h : log d ≤ a + log c) : d ≤ exp a * c := by
  rw [← exp_log hz,← exp_add]
  exact (exp_log hd).symm.le.trans (exp_le_exp.mpr h)

theorem small_g (hs : 5 ≤ s) : p s ∈ Icc (0:ℝ) (1/5) := by
  have hh : (5:ℝ) ≤ s := by exact_mod_cast hs
  exact ⟨(probs (by omega : 3 ≤ s)).1.le,one_div_le_one_div_of_le (by norm_num) hh⟩

theorem large_c_bounds (hs : 5 ≤ s) :
    exp 1 * cMin.val (p s) ≤ 1+odds s ∧ 1+odds s ≤ exp 1 * cMax.val (p s) := by
  have h := small_g hs
  have hs' : 3 ≤ s := by omega
  have h₁ := cMin_bound _ h
  have h₂ := cMax_bound _ h
  rw [gap_identity hs',one_mul] at h₁
  rw [gap_identity hs',neg_one_mul,neg_nonneg] at h₂
  have hh := (probs hs').1
  exact ⟨compare_log (cMin_pos _ h) (group_pos hs').1
    (by linarith only [nonneg_of_mul_nonneg_right h₁ hh]),
    compare_log' (cMax_pos _ h) (group_pos hs').1
    (by linarith only [nonpos_of_mul_nonpos_right h₂ hh])⟩

theorem large_b_bounds (hs : 5 ≤ s) :
    exp (-1) * bMin.val (p s) ≤ baseMass s ∧ baseMass s ≤ exp (-1) * bMax.val (p s) := by
  have h := small_g hs
  have hs' : 3 ≤ s := by omega
  have h₁ := bMin_bound _ h
  have h₂ := bMax_bound _ h
  rw [gap_identity hs',one_mul] at h₁
  rw [gap_identity hs',neg_one_mul,neg_nonneg] at h₂
  have hh := (probs hs').1
  exact ⟨compare_log (bMin_pos _ h) (group_pos hs').2
    (by linarith only [nonneg_of_mul_nonneg_right h₁ hh]),
    compare_log' (bMax_pos _ h) (group_pos hs').2
    (by linarith only [nonpos_of_mul_nonpos_right h₂ hh])⟩

theorem large_ratio_bounds (hs : 5 ≤ s) :
    ratioMin.val (p s) ≤ baseMass s * (1+odds s) ∧
      baseMass s * (1+odds s) ≤ ratioMax.val (p s) := by
  have h := small_g hs
  have hs' : 3 ≤ s := by omega
  have h₁ := ratioMin_bound _ h
  have h₂ := ratioMax_bound _ h
  rw [gap_identity hs',one_mul] at h₁
  rw [gap_identity hs',neg_one_mul,neg_nonneg] at h₂
  have hh := (probs hs').1
  obtain ⟨hc,hb⟩ := group_pos hs'
  rw [← log_le_log_iff (ratioMin_pos _ h) (mul_pos hb hc),
    ← log_le_log_iff (mul_pos hb hc) (ratioMax_pos _ h), log_mul hb.ne' hc.ne']
  constructor <;> linarith only [nonneg_of_mul_nonneg_right h₁ hh,
    nonpos_of_mul_nonpos_right h₂ hh]

theorem exp_bounds : 271828/100000 < exp 1 ∧ exp 1 < 271829/100000 ∧
    36787/100000 < exp (-1) ∧ exp (-1) < 36788/100000 := by
  rw [exp_neg,← one_div,lt_div_iff₀ (exp_pos 1),div_lt_iff₀ (exp_pos 1)]
  constructor
  · linarith [exp_one_gt_d9]
  refine ⟨?_,?_,?_⟩ <;> linarith [exp_one_gt_d9,exp_one_lt_d9]

theorem cubic_bounds (hs : 4 ≤ s) :
    (exp 1 * cMin.val (p s) ≤ 1+odds s ∧ 1+odds s ≤ exp 1 * cMax.val (p s)) ∧
    (exp (-1) * bMin.val (p s) ≤ baseMass s ∧ baseMass s ≤ exp (-1) * bMax.val (p s)) ∧
    (ratioMin.val (p s) ≤ baseMass s * (1+odds s) ∧
      baseMass s * (1+odds s) ≤ ratioMax.val (p s)) := by
  rcases hs.eq_or_lt with h | h
  · subst s
    obtain ⟨h₁,h₂,h₃,h₄⟩ := exp_bounds
    norm_num [cMin,cMax,bMin,bMax,ratioMin,ratioMax,Approx.val,odds,baseMass,x,p,q]
    exact ⟨⟨by linarith only [h₂],by linarith only [h₁]⟩,by linarith only [h₄],by linarith only [h₃]⟩
  exact ⟨large_c_bounds h,large_b_bounds h,large_ratio_bounds h⟩

theorem rho_bounds (hs : 4 ≤ s) :
    p s/2 - p s^2/6 + 11/100*p s^3 ≤ rho s ∧
    rho s ≤ p s/2 - p s^2/6 + 13/100*p s^3 := by
  obtain ⟨hl,hh⟩ := (cubic_bounds hs).2.2
  simp only [ratioMin,ratioMax,Approx.val] at hl hh
  have hp := (probs (by omega : 3 ≤ s)).1
  rw [rho,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

open Bernstein

theorem parameter_ranges (hs : 4 ≤ s) :
    Clo (p s) ≤ odds s ∧ odds s ≤ Chi (p s) ∧
    blo (p s) ≤ baseMass s ∧ baseMass s ≤ bhi (p s) := by
  rcases hs.eq_or_lt with hs | hs
  · subst s
    norm_num [Clo,Chi,blo,bhi,odds,baseMass,x,p,q]
  have hp := small_g hs
  obtain ⟨⟨hc,hc'⟩,⟨hb,hb'⟩,_⟩ := cubic_bounds hs.le
  obtain ⟨he₁,he₂,he₃,he₄⟩ := exp_bounds
  have h₁ := (mul_le_mul_of_nonneg_right he₁.le (cMin_pos _ hp).le).trans hc
  have h₂ := hc'.trans (mul_le_mul_of_nonneg_right he₂.le (cMax_pos _ hp).le)
  have h₃ := (mul_le_mul_of_nonneg_right he₃.le (bMin_pos _ hp).le).trans hb
  have h₄ := hb'.trans (mul_le_mul_of_nonneg_right he₄.le (bMax_pos _ hp).le)
  simp only [Approx.val,cMin,cMax,bMin,bMax] at h₁ h₂ h₃ h₄
  unfold Clo Chi blo bhi
  have h₅ := mul_le_mul_of_nonneg_left hp.2 (sq_nonneg (p s))
  have h₆ := pow_nonneg hp.1 3
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem simple_ranges (hs : 4 ≤ s) :
    1717/1000-1395/1000*p s < odds s ∧ odds s < 1723/1000-1395/1000*p s ∧
    odds s < 172/100-135/100*p s ∧ 244/100 * baseMass s < 1 ∧
    5/3 < (1+p s)*odds s ∧ (1+p s)*(1+odds s) < 3 ∧
    p s * odds s < 28/100*(1+p s) := by
  have hp := (probs (by omega : 3 ≤ s)).1.le
  have hu : p s ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hs)
  obtain ⟨hc,hc',_,hb'⟩ := parameter_ranges hs
  have hl := (odds_lower _ hp hu).trans_le hc
  exact ⟨hl,hc'.trans_lt (odds_upper _ hp hu),hc'.trans_lt (odds_sloped _ hp hu),
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 244/100)).trans_lt (mass_upper _ hp hu),
    (scaled_lower _ hp hu).trans_le (mul_le_mul_of_nonneg_left hl.le (by positivity)),
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc') (by positivity)).trans_lt (scaled_upper _ hp hu),
    (mul_le_mul_of_nonneg_left hc' hp).trans_lt (odds_product _ hp hu)⟩

end LogComparison
end
end FixT
