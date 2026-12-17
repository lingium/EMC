module

public import FixT.HeavyWitness
public import FixT.HeavyField
public import FixT.HeavyCoord

/-! The common domain of both jump probabilities, including all unmarked points. -/

@[expose] public section
open Filter
namespace FixT.Heavy
noncomputable section
variable {s : ℕ} {b : Chain s}

theorem data_big (hs : 4 ≤ s) : (input s).small = false := by simp [input,show s ≠ 3 by omega]
theorem data_small : (input 3).small = true := by decide
theorem data_g (s : ℕ) : (input s).g = p s := rfl
theorem data_x (s : ℕ) : (input s).x = x (s+1) := by simp [input,Data.x,x,baseMass]

theorem eta_budget (hs : 3 ≤ s) :
    (input s).aHat ≤ (1+odds (s+1)*(p s)^2)*(input s).eta := by
  rcases hs.eq_or_lt with he|he
  · subst s;norm_num [Data.aHat,Data.eta,input,x,q,p,odds]
  have hc : 144/100 ≤ odds (s+1) := by
    have hh := (LogComparison.simple_ranges he).2.2.2.1
    have hx : 1-x (s+1) = baseMass s := by simp [baseMass,x]
    rw [odds,le_div_iff₀ (by rw [hx];exact (LogComparison.group_pos hs).2)]
    linarith
  rw [Data.aHat,Data.eta,data_big he,data_g]
  simp only [Bool.false_eq_true,ite_false]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (p s)),sq_nonneg (p s)]

theorem peak_bounds (hs : 3 ≤ s) (hu : Upper s) (h : HeavyCase s b) (k : b.Peak) :
    (input s).aL ≤ b.a ∧ b.a ≤ (input s).aH ∧ k.η ≤ (input s).eta := by
  obtain ⟨h₁,h₂⟩ := k.cap_negative hs hu h.mass
  have hl : (input s).aL ≤ b.a := by
    change p s/4 ≤ b.a
    linarith only [k.mass hs hu,mul_le_mul_of_nonneg_left h.mass (probs hs).1.le]
  refine ⟨hl,?_⟩
  rcases hs.eq_or_lt with he|he
  · subst s
    norm_num [Data.aH,Data.eta,input]
    exact ⟨by linarith [(b.mass_small (by decide) (by decide)).2 rfl],by linarith [h₁ rfl]⟩
  rw [Data.aH,Data.eta,data_big he]
  exact ⟨(h₂ he).2.le,(h₂ he).1.le⟩

theorem all_eta (hs : 3 ≤ s) (hu : Upper s) (h : HeavyCase s b) {i : ℕ → ℕ}
    (f : Falling b i) :
    f.η ≤ (input s).eta ∧ (input s).aHat*f.η ≤ b.a*(input s).eta := by
  obtain ⟨k,hk⟩ := h.peak hs
  have he := le_of_tendsto_of_tendsto f.ηlim k.low
    (((hk f).and (f.down hs hu)).mono fun n hn => hn.1 hn.2.2.1)
  refine ⟨he.trans (peak_bounds hs hu h k).2.2,?_⟩
  obtain ⟨_,ha,hb,_⟩ := f.constraints hs hu
  have hbudget : (1+odds (s+1)*p s^2)*f.η ≤ b.a := by
    linarith only [ha,mul_le_mul_of_nonneg_left hb (probs hs).1.le]
  linarith only [mul_le_mul_of_nonneg_right (eta_budget hs) f.ηpos,
    mul_le_mul_of_nonneg_right hbudget (checked hs).eta.le]

end
end FixT.Heavy
