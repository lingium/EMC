module

public import FixT.Prefix
public import FixT.Clique

/-! A one-sided prefix comparison suffices, applied to three subfamilies. -/

@[expose] public section

open Finset Filter Topology LargeKT LargeKT.Bridge

namespace FixT
noncomputable section

variable {k t n N m d : ℕ} {F : Family} {X E : Edge} {w : ℕ → ℝ} {ε : ℝ}

def Agrees (n m : ℕ) (Y X : Edge) : Prop :=
  ∀ i, i < m ∨ n ≤ i + m → (i ∈ X ↔ i ∈ Y)

def Dominates (n k : ℕ) (w : ℕ → ℝ) (Y X : Edge) : Prop :=
  ∀ r ≤ n, count Y r ≤ count X r + w r * ((k:ℝ) - #X)

def Comparison (t n k m : ℕ) (w : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ G ⊆ LargeKT.slice n k, ∀ P : Edge → Prop,
    (∀ Y ∈ G, ∀ X ⊆ range n, Agrees n m Y X → Dominates n k w Y X → P X) →
    mass (LargeKT.slice n k) G ≤ prob t (range n) P + ε

def Smoothing (t d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ (m : ℕ) (w : ℕ → ℝ),
    t-1 ≤ m ∧ d ≤ m ∧ Weights (ground t d k) m w ∧ Comparison t (ground t d k) k m w ε

def accepts (T : Table) (N n : ℕ) (X : Edge) : Prop :=
  if Disjoint X (range n \ range N) then T.B (X ∩ range N) else T.K (X ∩ range N)

theorem accepts_prob (T : Table) (ht : 3 ≤ t) (hn : n = N+d) :
    prob t (range n) (accepts T N n) = T.charge t N d := by
  let V := range N
  let U := range n \ V
  have hv : V ⊆ range n := range_mono (by omega)
  have hd : Disjoint V U := disjoint_sdiff_self_right
  have hu : #U = d := by
    rw [show #U = _ from card_sdiff_of_subset hv, card_range, show #V = N from card_range _]
    omega
  have h0 : bern (p t) U (fun A => flag (#A = 0)) = q t ^ d := by
    rw [bern_count, binWeight, hu, show 1-p t = q t by linarith [(probs ht).2.2]]
    simp
  have hA : ∀ Y : Edge, flag (accepts T N n Y) =
      flag (T.K (Y ∩ V)) +
        (flag (T.B (Y ∩ V)) - flag (T.K (Y ∩ V))) * flag (#(Y ∩ U) = 0) := by
    intro Y
    change flag (if Disjoint Y U then T.B (Y ∩ V) else T.K (Y ∩ V)) = _
    by_cases h : Disjoint Y U
    · rw [ite_eq_left h, flag_of _ (card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp h))]
      ring
    · rw [ite_eq_right h, flag_not _ (mt (fun h => disjoint_iff_inter_eq_empty.mpr
        (card_eq_zero.mp h)) h)]
      ring
  unfold prob
  simp_rw [hA]
  rw [bern_add, bern_marginal hv (p t) (fun Y => flag (T.K Y))]
  have hm := bern_union_product hd (p t)
    (fun A => flag (T.B A) - flag (T.K A)) (fun A => flag (#A = 0))
  rw [union_sdiff_of_subset hv, h0, bern_sub] at hm
  rw [hm, mul_comm]
  rfl

theorem Dominates.covers_core (hw : Weights n m w) (hn : n = N+d)
    (hx : X ⊆ range n) (he : E ∈ F) (h : Dominates n k w E X)
    {a : ℕ} (ha : a ≤ #(X ∩ (range n \ range N))) :
    covers w k N F a (X ∩ range N) := by
  have hu : X ∩ (range n \ range N) = X \ range N := by
    rw [← inter_sdiff_assoc, inter_eq_left.mpr hx]
  rw [hu] at ha
  have hc : #(X ∩ range N) + a ≤ #X := by
    have := card_sdiff_add_card_inter X (range N)
    omega
  refine ⟨E,he,fun r hr => (h r (by omega)).trans ?_⟩
  have heq : count (X ∩ range N) r = count X r := by
    rw [count, inter_assoc, inter_eq_right.mpr (range_mono hr), count]
  rw [heq]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (hw.nonneg r)
  linarith [show (↑(#(X ∩ range N)) : ℝ) + a ≤ #X by exact_mod_cast hc]

theorem Comparison.total (hw : Weights n m w) (hn : n = N+d) (ht : 3 ≤ t)
    (hc : Comparison t n k m w ε) (hf : F ⊆ LargeKT.slice n k) :
    mass (LargeKT.slice n k) F ≤ (table w k N F).charge t N d + ε := by
  rw [← accepts_prob _ ht hn]
  apply hc F hf
  intro Y hy X hx _ h
  unfold accepts
  split
  · exact h.covers_core hw hn hx hy (Nat.zero_le _)
  · rename_i hne
    exact h.covers_core hw hn hx hy (card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hne))

theorem Comparison.away (hw : Weights n m w) (hn : n = N+d) (hm : t-1 ≤ m)
    (hc : Comparison t n k m w ε) (hf : F ⊆ LargeKT.slice n k) :
    outside n k t F ≤ (table w k N F).avoid t N + ε := by
  let G := (range n \ range (t-1)).powersetCard k ∩ F
  have hg : G ⊆ LargeKT.slice n k := (inter_subset_right ..).trans hf
  have heq : outside n k t F = mass (LargeKT.slice n k) G := by
    rw [mass, inter_eq_right.mpr hg, card_slice]; rfl
  rw [heq, Table.avoid, prob, ← bern_marginal (range_mono (show N ≤ n by omega))]
  apply hc G hg
  intro Y hy X hx hag h
  obtain ⟨hy',hyF⟩ := mem_inter.mp hy
  refine ⟨h.covers_core hw hn hx hyF (Nat.zero_le _), disjoint_left.mpr ?_⟩
  intro i hi hi'
  have hiy := (hag i (.inl ((mem_range.mp hi').trans_le hm))).mp (mem_inter.mp hi).1
  exact (mem_sdiff.mp ((mem_powersetCard.mp hy').1 hiy)).2 hi'

theorem Comparison.exterior (hw : Weights n m w) (hn : n = N+d) (hm : d ≤ m)
    (hc : Comparison t n k m w ε) (hf : F ⊆ LargeKT.slice n k) :
    mass (LargeKT.slice n k) (F \ LargeKT.slice N k) ≤ (table w k N F).high t N + ε := by
  rw [Table.high, prob, ← bern_marginal (range_mono (show N ≤ n by omega))]
  apply hc _ ((sdiff_subset ..).trans hf)
  intro Y hy X hx hag h
  obtain ⟨hyF,hy'⟩ := mem_sdiff.mp hy
  obtain ⟨hys,hyc⟩ := mem_slice.mp (hf hyF)
  have hns : ¬Y ⊆ range N := fun he => hy' (mem_slice.mpr ⟨he,hyc⟩)
  obtain ⟨i,hiy,hi⟩ := not_subset.mp hns
  have hni : N ≤ i := le_of_not_gt (mt mem_range.mpr hi)
  apply h.covers_core hw hn hx hyF
  exact card_pos.mpr ⟨i,mem_inter.mpr ⟨(hag i (.inr (by omega))).mpr hiy,
    mem_sdiff.mpr ⟨hys hiy,hi⟩⟩⟩

end
end FixT
