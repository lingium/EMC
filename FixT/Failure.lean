module

public import FixT.Bilinear
public import FixT.Coloring

/-! Lower bounds for the zero level in the extremal ratio problem. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

variable {t s : ℕ} {V : Edge} {T : Table}

def Table.zero (T : Table) (A : Edge) : Prop := ¬ T.B A

theorem Table.zero_mass (T : Table) (t : ℕ) (V : Edge) :
    prob t V T.zero = 1 - prob t V T.B := by
  have h (A : Edge) : flag (T.zero A) = 1 - flag (T.B A) := by
    by_cases ha : T.B A <;> simp [Table.zero,flag,ha]
  simp only [prob,h,bern_sub,bern_one]

theorem Table.score_eq (T : Table) (t N : ℕ) :
    T.score t N - x t = (1-x t) * prob t (range N) T.K - x t * prob t (range N) T.zero := by
  rw [zero_mass,score,middle,positive,high]
  ring

theorem Table.Legal.joint_lower (ht : 3 ≤ s+1) (h : T.Legal V (s+1))
    (hn : ∀ A ⊆ V, T.K A → T.B A) :
    p s * prob (s+1) V T.K ≤ Cube.pair (p (s+1)) V (fun A => flag (T.K A))
      (Cube.disjointAvg (p s) V (fun A => flag (T.zero A))) := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hs : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  rw [prob, ← bern_mul, Cube.pair]
  apply bern_le hp.le (by linarith)
  intro A ha
  by_cases hk : T.K A
  · rw [flag_of _ hk, mul_one, one_mul]
    have hh := h.failure_conditional (by omega) ha (hn A ha hk) hk
    rw [p, div_le_iff₀ hs,mul_comm]
    exact hh
  · rw [flag_not _ hk,mul_zero,zero_mul]

theorem Table.Legal.ratio_upper (ht : 3 ≤ s+1) (h : T.Legal V (s+1))
    (hn : ∀ A ⊆ V, T.K A → T.B A) :
    prob (s+1) V T.K ≤ s * prob (s+1) V T.zero := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hpt : (0:ℝ) < ↑(s+1:ℕ) := Nat.cast_pos.mpr (by omega)
  have h₀ : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hsum := partition_average (t := s+1) (by omega) V
    (fun A => (s:ℝ)*flag (T.zero A) - flag (T.K A)) 0
  have hpoint : ∀ A : Fin (s+1) → Edge, Partition V A →
      (0:ℝ) ≤ ∑ j, ((s:ℝ)*flag (T.zero (A j)) - flag (T.K (A j))) := by
    intro A ha
    rw [sum_sub_distrib, ← mul_sum, sub_nonneg]
    by_cases hex : ∃ j, T.K (A j)
    · obtain ⟨j,hj⟩ := hex
      obtain ⟨i,hi⟩ := h.partition ha j hj
      have hi' : ¬ T.K (A i) := fun hk => hi (hn _ (ha.sub i) hk)
      have hb : 1 ≤ ∑ l, flag (T.zero (A l)) :=
        (flag_of _ (show T.zero (A i) from hi)).ge.trans
          (single_le_sum (f := fun l => flag (T.zero (A l))) (fun _ _ => flag_nonneg _) (mem_univ i))
      have hk : ∑ l, flag (T.K (A l)) ≤ (s:ℝ) := by
        rw [← add_sum_erase _ _ (mem_univ i), flag_not _ hi', zero_add]
        refine (sum_le_sum (fun l _ => flag_le_one (T.K (A l)))).trans ?_
        simp [card_erase_of_mem]
      exact hk.trans (le_mul_of_one_le_right h₀ hb)
    · push Not at hex
      simp only [flag_not _ (hex _),sum_const_zero]
      exact mul_nonneg h₀ (sum_nonneg fun _ _ => flag_nonneg _)
  have hh := hsum hpoint
  rw [bern_sub,bern_mul] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hpt)

theorem Table.Legal.failure_mass (hs : 3 ≤ s) (h : T.Legal V (s+1))
    (hn : ∀ A ⊆ V, T.K A → T.B A) :
    let κ := prob (s+1) V T.K
    let δ := prob (s+1) V T.zero
    p s * κ / (1+3*p s/2) ≤ κ*δ + p s/6*((κ+δ)*(1-κ-δ)) := by
  let K := fun A => flag (T.K A)
  let D := fun A => flag (T.zero A)
  obtain ⟨hp,hq,hpq⟩ := probs (show 3 ≤ s+1 by omega)
  obtain ⟨hg,_,_⟩ := probs hs
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hg' : p s ≤ 1/2 := by rw [p,div_le_iff₀ (by linarith : (0:ℝ) < s)]; linarith
  have hgz : p s * (1-p (s+1)) = p (s+1) := by
    have : (0:ℝ) < s := by linarith
    rw [p,p,Nat.cast_succ]
    field_simp
    ring
  have hv : Cube.pair (p (s+1)) V (fun A => K A + D A) (fun A => K A + D A) =
      bern (p (s+1)) V (fun A => K A + D A) := by
    apply bern_congr
    intro A ha
    by_cases hk : T.K A
    · simp [K,D,flag,Table.zero,hk,hn A ha hk]
    · by_cases hb : T.B A <;> simp [K,D,flag,Table.zero,hk,hb]
  have hu := Cube.disjoint_average (V := V) (f := K) (h := D) hp (by linarith)
    hg.le hg' hgz (fun _ _ => flag_nonneg _) (fun _ _ => flag_nonneg _)
  rw [Cube.variance,hv,bern_add] at hu
  refine (div_le_div_of_nonneg_right (h.joint_lower (by omega) hn)
    (by positivity : 0 ≤ 1+3*p s/2)).trans (hu.trans ?_)
  dsimp only [prob,K,D]
  exact le_of_eq (by ring)

theorem Table.Legal.failure_gap (hs : 3 ≤ s) (h : T.Legal V (s+1))
    (hn : ∀ A ⊆ V, T.K A → T.B A)
    (hk : 0 < prob (s+1) V T.K) (hle : prob (s+1) V T.zero ≤ prob (s+1) V T.K) :
    p s / 3 ≤ prob (s+1) V T.zero := by
  let κ := prob (s+1) V T.K
  let δ := prob (s+1) V T.zero
  have hg := (probs hs).1
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hg' : p s ≤ 1/3 := by rw [p,div_le_iff₀ (by linarith : (0:ℝ) < s)]; linarith
  have hd : 0 ≤ δ := (prob_bounds (by omega) _ _).1
  have h₁ : 2/3 * (p s * κ) ≤ p s * κ / (1+3*p s/2) := by
    rw [le_div_iff₀ (by positivity)]
    have hκ : 0 < κ := hk
    linarith only [mul_le_mul_of_nonneg_right hg' (mul_pos hg hκ).le]
  have h₂ : (κ+δ)*(1-κ-δ) ≤ 2*κ := by
    change δ ≤ κ at hle
    nlinarith only [hle,sq_nonneg (κ+δ)]
  have h₃ : 2/3 * (p s * κ) ≤ κ*δ + p s/6*((κ+δ)*(1-κ-δ)) :=
    h₁.trans (h.failure_mass hs hn)
  apply (mul_le_mul_iff_right₀ (show 0 < κ from hk)).mp
  change κ * _ ≤ κ * δ
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ hg.le]

end
end FixT
