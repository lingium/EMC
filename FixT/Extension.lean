module

public import FixT.Legal
public import FixT.Smoothing

/-! Exact hypotheses of the analytic induction. The head is protected only for
stability. The induction hypothesis for the upper bound works on any ground. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge

namespace FixT
noncomputable section
variable {T : Table} {V H : Edge} {t N : ℕ}

def Table.value (T : Table) (t : ℕ) (V : Edge) :=
  prob t V T.K + x t * (prob t V T.B - prob t V T.K)

def Upper (t : ℕ) : Prop :=
  ∀ V : Edge, ∀ T : Table, T.Legal V t → Below V T.K T.B → T.value t V ≤ x t

structure Standard (t : ℕ) (V : Edge) (T : Table) : Prop where
  legal : T.Legal V t
  nested : Below V T.K T.B
  extend : T.Extends V
  unate : T.Unate V

structure Protected (t : ℕ) (V H : Edge) (T : Table) : Prop extends Standard t V T where
  sub : H ⊆ V
  size : #H = t-1
  headB : Head V H T.B
  headK : Head V H T.K
  inc : ∀ i ∈ H, T.Up V i

def Stable (t : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ V H : Edge, ∀ T : Table,
    Protected t V H T → x t - δ ≤ T.value t V → prob t V T.B - prob t V T.K ≤ δ →
    prob t V (fun A => T.B A ∧ Disjoint A H) ≤ ε

theorem standardize (h : T.Legal V t) (hn : Below V T.K T.B) :
    ∃ W : Edge, ∃ U : Table, Standard t W U ∧
      prob t W U.K = prob t V T.K ∧ prob t W U.B = prob t V T.hull.B := by
  have hb : Below V T.hull.K T.hull.B := fun A ha hk => .inl (hn A ha hk)
  obtain ⟨W,U,_,hl,hu,he,hd,hB,hK,_⟩ := normalize (R := V) (H := ∅)
    (h.hull hn) hb (Table.hull_extends hn) (empty_subset _) (Subset.refl _) (by simp)
    (by simp [Head]) (by simp [Head]) (by simp) (fun _ hi hni => (hni hi).elim)
  exact ⟨W,U,⟨hl,hu,he,hd⟩,hK,hB⟩

theorem upper_of_standard (ht : 3 ≤ t)
    (h : ∀ V T, Standard t V T → T.value t V ≤ x t) : Upper t := by
  intro V T hl hn
  obtain ⟨W,U,hs,hK,hB⟩ := standardize hl hn
  have hh := h W U hs
  rw [Table.value,hK,hB] at hh
  have hm : prob t V T.B ≤ prob t V T.hull.B := prob_mono ht fun _ _ hb => .inl hb
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hm le_rfl)
    (by linarith [(phase_bounds ht).1] : 0 ≤ x t))) hh

theorem protect (hN : t-1 ≤ N) (ho : T.Ordered t N) :
    ∃ W : Edge, ∃ U : Table, Protected t W (range (t-1)) U ∧
      prob t W U.B = T.positive t N ∧ prob t W U.K = T.high t N ∧
      prob t W (fun A => U.B A ∧ Disjoint A (range (t-1))) = T.avoid t N := by
  let H := range (t-1)
  let V := range N
  have hv : H ⊆ V := range_mono hN
  have hleft {P} (hp : PrefersLeft V P) : Head V H P := by
    intro i hi j hj hj' A ha hai haj
    have hij := (mem_range.mp hi).trans_le (le_of_not_gt (mt mem_range.mpr hj'))
    exact fun he => hp A ha i (hv hi) j hj hij he hai haj
  have hup : ∀ i ∈ H, T.Up V i := fun i hi A ha => ⟨ho.incB A ha i hi,ho.incK A ha i hi⟩
  obtain ⟨W,U,hw,hl,hu,he,hd,hB,hK,ha,hb,hk,hi⟩ := normalize (R := V \ H)
    ho.legal ho.nested ho.extend hv (sdiff_subset ..) disjoint_sdiff_self_left
    (hleft ho.leftB) (hleft ho.leftK) hup (fun i hiv hn =>
      .inl (hup i (Classical.byContradiction fun hi => hn (mem_sdiff.mpr ⟨hiv,hi⟩))))
  exact ⟨W,U,⟨⟨hl,hu,he,hd⟩,hv.trans hw,card_range _,hb,hk,hi⟩,hB,hK,ha⟩

theorem extension_of_upper_stable (hu : Upper t) (hs : Stable t) : Extension t := by
  constructor
  · exact fun N _ T ho => hu (range N) T ho.legal ho.nested
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hs ε hε
  refine ⟨δ,hδ,?_⟩
  intro N hN T ho hnear hm
  obtain ⟨W,U,hp,hB,hK,ha⟩ := protect hN ho
  rw [← ha]
  apply h _ _ _ hp
  · rw [Table.value,hB,hK]; exact hnear
  · rw [hB,hK]; exact hm

theorem strip_of_upper_stable (ht : 3 ≤ t) (hu : Upper t) (hs : Stable t) : Strip t :=
  strip_of_extension ht (extension_of_upper_stable hu hs)

end
end FixT
