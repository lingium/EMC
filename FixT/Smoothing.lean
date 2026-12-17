module

public import FixT.Rank
public import FixT.Scale
public import FixT.Reduction

/-! One-sided transfer from a slice to a product measure, at both critical sizes. -/

@[expose] public section
open Finset LargeKT Filter Topology

namespace FixT

variable {n k t d a b u v B : ℕ}

theorem centering (ht : 3 ≤ t) (hd : 1 ≤ d) (hu : d ≤ t-1)
    (hn : n = ground t d k) (hB : 2*t ≤ B) :
    |(n:ℝ)*p t-k| ≤ (B:ℝ)/2 := by
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr (by omega)
  have h₁ : (k:ℝ)*t ≤ n := by exact_mod_cast (hn ▸ ground_ge ht hd k : k*t ≤ n)
  have h₂ : (n:ℝ) ≤ (k:ℝ)*t + t := by
    exact_mod_cast (show n ≤ k*t+t by unfold ground at hn; omega)
  have h₃ : (1:ℝ) ≤ (B:ℝ)/2 := by
    linarith [show (2:ℝ) ≤ B by exact_mod_cast (show 2 ≤ B by omega)]
  rw [p, ← mul_div_assoc, mul_one, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mpr h₁))]
  refine le_trans ?_ h₃
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  linarith

theorem compare (ht : 3 ≤ t) (hk : 2 ≤ k) (hn : 2*k ≤ n) (hnt : n ≤ 2*t*k)
    (ha : t ≤ a) (hab : a ≤ b) (hb : 4*b ≤ n)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hBp : 2*t ≤ B) (hB : 2*B ≤ n)
    (hc : |(n:ℝ)*p t-k| ≤ (B:ℝ)/2)
    {ε : ℝ} (he : 16*(t:ℝ)*u/Real.sqrt a + 16*(t:ℝ)*v/Real.sqrt b +
      changeError n a b u v B + 4*(n:ℝ)/B^2 ≤ ε) :
    Comparison t n k a (ramp n a) ε := by
  intro G hg P hp
  obtain ⟨H,hh,hG,h₁⟩ := raise_mass hk hn hnt (by omega : 0 < a) (by omega) u hg
  obtain ⟨J,hj,hH,h₂⟩ := raise_mass hk hn hnt (by omega : 0 < b) hb v hh
  have h : Transport n a b u v J P := by
    intro Z hz X hx D hd hr hrel
    obtain ⟨W,hw,hwz⟩ := h₂ Z hz
    obtain ⟨Y,hy,hyw⟩ := h₁ W hw
    obtain ⟨hagr,hdom⟩ := compensate (by omega) hab hyw hwz (hj hz) hx hd hr hrel
    exact hp Y hy X hx hagr hdom
  have hav := rank_average ht (by omega) (show k ≤ n by omega) hB hab hb hu hv
    (by omega) hc h
  linarith only [hG,hH,hav,he]

/-- Uniformly over all families, the three comparisons can use the same weights. -/
theorem smoothing (ht : 3 ≤ t) (hd : 1 ≤ d) (hu : d ≤ t-1) : Smoothing t d := by
  intro ε hε
  filter_upwards [scales ht hd hu ε hε] with k h
  obtain ⟨a,b,u,v,B,hk,hn,hnt,ha,hab,hb,h₁,h₂,hBp,hB,he⟩ := h
  exact ⟨a, ramp (ground t d k) a, by omega, by omega, ramp_weights (by omega) (by omega),
    compare ht hk hn hnt ha hab hb h₁ h₂ hBp hB (centering ht hd hu rfl hBp) he⟩

theorem strip_of_extension (ht : 3 ≤ t) (he : Extension t) : Strip t :=
  strip_of_extension_and_smoothing ht he (fun _ => smoothing ht)

end FixT
