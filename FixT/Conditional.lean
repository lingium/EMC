module

public import FixT.Upgrade

/-! Pointwise constraints on conditional expectations. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT
noncomputable section
variable {T : Table} {X V : Edge} {s j : ℕ}

def Table.Z (T : Table) (s : ℕ) (V X : Edge) :=
  -Cube.disjointAvg (p s) V (T.J s) X / p s

theorem z_nonneg (hs : 3 ≤ s) (hu : Upper s) (h : T.Legal V (s+1))
    (hn : Below V T.K T.B) (hx : X ⊆ V) (hb : T.B X) : 0 ≤ T.Z s V X := by
  have hh := hu.mean_nonpos hs (h.section_legal hx hb)
    (fun Y hy => hn Y (hy.trans (sdiff_subset ..)))
  exact div_nonneg (neg_nonneg.mpr hh) (probs hs).1.le

theorem Table.dummy_increment (T : Table) (s : ℕ) (j : ℕ) (A : Edge) (hj : j ∉ A) :
    (T.dummy j).increment s (insert j A) = T.increment s A := by
  have hb : (T.dummy j).boundary (insert j A) ↔ T.boundary A := by
    unfold boundary dummy
    simp only [erase_insert hj]
    constructor
    · rintro ⟨h,i,hi,he⟩
      rcases mem_insert.mp hi with rfl | hi
      · rw [erase_insert hj,erase_eq_of_notMem hj] at he
        exact (h he).elim
      · rw [erase_right_comm,erase_insert hj] at he
        exact ⟨h,i,hi,he⟩
    · rintro ⟨h,i,hi,he⟩
      exact ⟨h,i,mem_insert_of_mem hi, by rwa [erase_right_comm,erase_insert hj]⟩
  rw [increment,increment,hb]
  simp only [dummy, erase_insert hj]

theorem z_upgrade (hs : 3 ≤ s) (hu : Upper s) (h : T.Legal V (s+1))
    (hn : Below V T.K T.B) (hx : X ⊆ V) (hk : T.K X) :
    Cube.disjointAvg (p s) V (T.increment s) X ≤ T.Z s V X := by
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset V
  have hjx := notMem_mono hx hj
  have hjv := notMem_mono (sdiff_subset (s := V) (t := X)) hj
  have h' := h.dummy hj
  have hn' : Below (insert j V) (T.dummy j).K (T.dummy j).B :=
    fun _ ha => hn _ (erase_sub ha)
  have hk' : (T.dummy j).K X := by simpa [Table.dummy,erase_eq_of_notMem hjx] using hk
  have hp : Intersects (insert j V \ X) (fun Y => j ∈ Y) :=
    fun _ _ _ _ h₁ h₂ hd => disjoint_left.mp hd h₁ h₂
  have haux := conditional_upgrade hs hu h' hn' (hx.trans (subset_insert ..)) hk' hp
  have he : insert j V \ X = insert j (V \ X) := by ext; simp; grind
  rw [Cube.disjointAvg, he, bern_insert hjv, bern_insert hjv] at haux
  have hh : p s * bern (p s) (V \ X) (T.increment s) ≤ -bern (p s) (V \ X) (T.J s) := by
    rw [← bern_mul]
    refine le_trans (le_of_eq (bern_congr ?_)) (haux.trans (le_of_eq (congrArg Neg.neg (bern_congr ?_))))
    · intro A ha
      have hnA := notMem_mono ha hjv
      simp only [flag_not _ hnA,flag_of _ (mem_insert_self j A),zero_mul,mul_zero,one_mul,zero_add,
        Table.dummy_increment T s j A hnA]
    · intro A ha
      have hnA := notMem_mono ha hjv
      simp only [Table.J,Table.zero,Table.dummy,erase_insert hnA,erase_eq_of_notMem hnA]
      ring
  rw [Table.Z,le_div_iff₀ (probs hs).1,mul_comm]
  exact hh

theorem td_lower (hs : 3 ≤ s) (h : T.Legal V (s+1)) (hn : Below V T.K T.B)
    (hx : X ⊆ V) (hk : T.K X) :
    p s ≤ Cube.disjointAvg (p s) V (fun A => flag (T.zero A)) X := by
  rw [p,div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < s)),mul_comm]
  exact h.failure_conditional (by omega) hx (hn X hx hk) hk

end
end FixT
