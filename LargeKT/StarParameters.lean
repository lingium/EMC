module

public import LargeKT.LinkCompletion
public import LargeKT.TailBudget

/-! Choice of the number of free or anchored tail blocks in the star case. -/

@[expose] public section

open Filter Topology Finset

namespace LargeKT

noncomputable section

variable {η β ℓ a ε δ C H R p : ℝ} {t q d : ℕ}

private theorem selection_budget (hβ : 0 ≤ β) (hδ : 0 < δ) (hd : 0 < (d : ℝ))
    (hC : 0 < C) (ht : 0 < (t : ℝ)) (hε : 0 < ε)
    (hr : R = 30003 * C) (her : R * ε ≤ 1/4)
    (hh : 4 ≤ H * δ) (hp : p = 3 * C * (β + 1 / t))
    (ha : a = H * p) (ha' : 0 < a) (hq : (q : ℝ) ≤ d * p)
    (hl : 1/10000 ≤ ℓ ∨ 1/10000 ≤ t * β) (hlδ : δ ≤ 1/10000)
    (hsmall : 5000 * a^2 + p * (21 / 20) ≤ δ / 4)
    (hlim : 8 * H^2 * p * R ≤ 1) (hb : 2 * β ≤ δ) :
    5000 * a^2 * d + (q : ℝ) * (21 / 20) ≤ d * ℓ ∨
      (4 * a^2 * d + q * ε ≤ d * β ∧
      d * β + q * ε ≤ d * δ ∧
      2 * (a * d * ℓ + q) ≤ a * d * δ) := by
  have hp' : 0 < p := by rw [hp]; positivity
  by_cases hl' : δ/4 ≤ ℓ
  · left
    linarith [mul_le_mul_of_nonneg_left (hsmall.trans hl') hd.le]
  right
  have hlb : 1/10000 ≤ t * β := hl.resolve_left (by linarith)
  have hinv : 1 / (t : ℝ) ≤ 10000 * β := (div_le_iff₀ ht).mpr (by linarith)
  have hpr : p ≤ R * β := by
    rw [hp, hr]
    linarith [mul_le_mul_of_nonneg_left hinv hC.le]
  have hpe : p * ε ≤ β / 4 := by
    linarith [mul_le_mul_of_nonneg_right hpr hε.le, mul_le_mul_of_nonneg_right her hβ]
  have hqe : q * ε ≤ d * (β / 4) := by
    linarith [mul_le_mul_of_nonneg_right hq hε.le, mul_le_mul_of_nonneg_left hpe hd.le]
  have has : 8 * a^2 ≤ β := by
    rw [ha]
    linarith [mul_le_mul_of_nonneg_right hlim hβ,
      mul_le_mul_of_nonneg_left hpr (by positivity : 0 ≤ H^2 * p)]
  have hδa : 4 * p ≤ a * δ := by
    rw [ha]
    linarith [mul_le_mul_of_nonneg_right hh hp'.le]
  refine ⟨?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left has hd.le, mul_nonneg hd.le hβ]
  · linarith [mul_le_mul_of_nonneg_left hb hd.le, mul_nonneg hd.le hβ]
  · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hl') (mul_pos ha' hd).le,
      mul_le_mul_of_nonneg_left hδa hd.le]

def countTail (η β : ℝ) (t : ℕ) : ℕ := ⌊(2 / η) * (t * β + 1)⌋₊ + 1

theorem countTail_bounds (hη : 0 < η) (hβ : 0 ≤ β) (ht : 1000 ≤ t) :
    t * β + 1 ≤ ((countTail η β t + 1 : ℕ) : ℝ) * (η / 2) ∧
    (countTail η β t : ℝ) ≤ ((t / 2 : ℕ) : ℝ) * (3 * (2 / η + 1) * (β + 1 / (t : ℝ))) := by
  let x := 2 / η * (t * β + 1)
  have hx : 0 ≤ x := by unfold x; positivity
  have hl : x < countTail η β t := by
    rw [countTail, Nat.cast_succ]
    exact Nat.lt_floor_add_one x
  have hu : (countTail η β t : ℝ) ≤ x + 1 := by
    rw [countTail, Nat.cast_succ]
    exact add_le_add (Nat.floor_le hx) le_rfl
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hn : (t : ℝ) ≤ 3 * ((t / 2 : ℕ) : ℝ) :=
    by exact_mod_cast (show t ≤ 3 * (t / 2) by omega)
  constructor
  · have he : x * (η/2) = t * β + 1 := by unfold x; field_simp
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right hl.le hη.le]
  · have h' : x + 1 ≤ (2 / η + 1) * (β + 1 / t) * t := by
      have he : (β + 1 / (t : ℝ)) * t = t * β + 1 := by
        rw [add_mul, div_mul_cancel₀ _ ht'.ne', mul_comm]
      rw [mul_assoc, he]
      unfold x
      linarith [mul_nonneg ht'.le hβ]
    apply (hu.trans h').trans
    linarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2 / η + 1) * (β + 1 / t))]

private theorem remaining_size {b : CriticalExample} (h : Residual b)
    (hk : 8 ≤ b.k) (hq : 10*q ≤ b.t) :
    (b.t / 2) * b.k + b.k + q * b.k ≤ #(range b.n \ range b.t) ∧
    4 * ((b.k - 1) * (b.t - q)) + (b.t - q) + 4 * (q * b.k) ≤
      4 * #(range b.n \ range b.t) := by
  have hl := h.large
  have hn := b.hn
  have hw := h.window
  unfold CriticalExample.inWindow at hw
  have ht := Nat.le_mul_of_pos_left b.t (by omega : 0 < b.k)
  rw [tail_ground_card (range_mono (ht.trans hn)), card_range]
  constructor
  · have h1 : b.t ≤ (b.t - (b.t / 2 + 1 + q)) * b.k := by
      have hh := Nat.mul_le_mul_left (b.t - (b.t / 2 + 1 + q)) hk
      omega
    rw [Nat.sub_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm b.t] at h1
    omega
  · have h1 := Nat.mul_le_mul_right b.k (by omega : q ≤ b.t)
    have h2 := Nat.le_mul_of_pos_left (b.t - q) (by omega : 0 < b.k)
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub b.k, Nat.mul_comm b.k q]
    rw [Nat.mul_sub, Nat.mul_comm b.k q] at h2
    omega

theorem star_parameter_exclusion {b : CriticalExample} {K : ℕ}
    (h : Residual b) (hk : 8 ≤ b.k) (hkK : K ≤ b.k) (htK : 2*K ≤ b.t)
    (hslack : SlackLink η K) (hη : 0 < η)
    (hC : C = 2 / η + 1) (hδ : 0 < δ) (hlδ : δ ≤ 1/10000)
    (hε : 0 < ε) (he : 288 * (δ + δ^2) ≤ (ε^2 / 16)^3)
    (hd' : 1 / ((b.t / 2 : ℕ) : ℝ)^2 ≤ ε^2 / 16)
    (hr : R = 30003 * C) (her : R * ε ≤ 1/4)
    (hh : 4 ≤ H * δ) (hhη : 2 ≤ H * η)
    (hp : p = 3 * C * (b.tailDensity + 1 / b.t)) (hp' : p ≤ 1/10)
    (hsmall : 5000 * (H*p)^2 + p * (21 / 20) ≤ δ / 4)
    (hlim : 8 * H^2 * p * R ≤ 1) (hb : 2 * b.tailDensity ≤ δ) : False := by
  let q := countTail η b.tailDensity b.t
  let d := b.t / 2
  let s := b.t - q
  let V := range b.n \ range b.t
  let a := H * p
  let ℓ := density V (b.k - 1) (pureLink V b.k b.F (b.t - 1))
  have ht := h.large
  have ht' : 0 < (b.t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 1 ≤ d := by unfold d; omega
  have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hC' : 0 < C := by rw [hC]; positivity
  have hβ : 0 ≤ b.tailDensity := by rw [tail_density_eq]; exact mass_nonneg ..
  have hH : 0 < H := pos_of_mul_pos_left (by linarith : 0 < H * δ) hδ.le
  have hp0 : 0 < p := by rw [hp]; positivity
  have ha : 0 < a := mul_pos hH hp0
  obtain ⟨hcount, hq⟩ := countTail_bounds hη hβ ht
  have hq' : (q : ℝ) ≤ d * p := by rw [hp, hC]; exact hq
  have hqt : 10*q ≤ b.t := by
    have hle : (d : ℝ) ≤ b.t := Nat.cast_le.mpr (Nat.div_le_self ..)
    have hx : 10 * (q : ℝ) ≤ b.t := by
      linarith [mul_le_mul_of_nonneg_left hp' hdp.le]
    exact_mod_cast hx
  obtain ⟨hsize, hrem⟩ := remaining_size h hk hqt
  have hcap := selection_budget hβ hδ hdp hC' ht' hε hr her hh hp
    (show a = H*p from rfl) ha hq' (last_head_or_tail h) hlδ hsmall hlim hb
  rw [tail_density_eq] at hcap
  have hv : ∀ x ∈ V, b.t - 1 < x := by
    intro x hx
    have h' := (mem_sdiff.mp hx).2
    rw [mem_range] at h'
    omega
  obtain ⟨U, hu, hcard, hdef, hfree⟩ := remaining_link_obstruction (s := s)
    b.hk hd ha (by unfold s; omega) b.shifted h.free hv hsize
    (hlδ.trans (by norm_num : (1 : ℝ) / 10000 ≤ 1/4)) hε he hd' hcap
  have hs : K ≤ s := by unfold s; omega
  have hsl : 4 * ((b.k - 1) * s) + s ≤ 4 * #U := by
    unfold s
    change #(range b.n \ range b.t) ≤ _ at hcard
    omega
  have hv' : ∀ x ∈ U, s - 1 < x := by
    intro x hx
    have := hv _ (hu hx)
    unfold s; omega
  apply hfree
  apply hslack hkK hs hsl b.shifted hv'
  have h₁ : density V (b.k - 1) (missingLink V b.k b.F (s - 1)) ≤ η / 2 := by
    have ho := old_head_loss h (q := q) (by omega)
    exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (by omega : 0 < q+1) :
      0 < ((q+1 : ℕ) : ℝ))).mp (ho.trans hcount)
  have h₂ : (q : ℝ) ≤ a * d * (η / 2) := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left hhη (mul_pos hdp hp0).le]
  have hinc := (mul_le_mul_iff_right₀ (mul_pos ha hdp)).mp (hdef.trans h₂)
  linarith

end

end LargeKT
