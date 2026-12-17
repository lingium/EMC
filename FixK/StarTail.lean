module

public import FixK.StarGrid

/-! Extracting a partial rainbow matching outside the strong centers. -/

@[expose] public section

open Finset SharpTailMatching.Matching

namespace FixK.Star

variable {α : Type*} [DecidableEq α]

def avoid (G : Finset (Finset α)) (Q : Finset α) :=
  G.filter fun e => Disjoint e Q

def links (G : Finset (Finset α)) (H : Finset α) (x : α) :=
  G.filter fun e => e ∩ H = {x}

def strong (G : Finset (Finset α)) (H : Finset α) (A : ℕ) :=
  H.filter fun x => A < #(links G H x)

/-- Numerical hypotheses for the star argument. Each edge contains exactly
one color. The remaining vertices are partitioned into centers and a tail. -/
structure Input (C H V : Finset α) (G D : Finset (Finset α)) (k t m L A B J : ℕ) : Prop where
  hk : 2 ≤ k
  ht : 4*(k+1) ≤ t
  hm : 0 < m
  small : 8*(k+1)*m ≤ t
  colors : #C = t
  centers : #H = t-1
  space : (k-1)*t + 4*(k+1)*m ≤ #V
  dis : Disjoint H V
  sep : Disjoint C (H ∪ V)
  ground : IsOn (C ∪ (H ∪ V)) G
  uniform : IsUniform (k+1) G
  one : ∀ e ∈ G, #(e ∩ C) = 1
  full : ∀ e ⊆ C ∪ (H ∪ V), #e = k+1 → #(e ∩ C) = 1 →
    ¬Disjoint e H → e ∈ G ∨ e ∈ D
  missing : IsUniform (k+1) D
  average : (k+1)*#D < m*B
  codeg : CodegreesAtMost (C ∪ (H ∪ V)) G J
  room : (k+1)*(2*m)*J ≤ A
  scale : 4*(k+1)*A ≤ t*L
  positive : 0 < A
  cutoff : A ≤ B
  separation : A+B ≤ t*L
  grid : (k+1)*B < (t-2*m-1).descFactorial k
  rich : ∀ x ∈ H, t*L ≤ #(links G H x) + degree D x
  order : ∀ x ∈ H, ∀ v ∈ V, degree (avoid G H) v ≤ #(links G H x)
  defects : ∀ i ∈ C, degree D i ≤ degree (avoid G H) i
  supply : ∀ Q ⊆ H, ∀ i ∈ C, (#H - #Q)*L < degree (avoid G Q) i

namespace Input

variable {C H V : Finset α} {G D M : Finset (Finset α)} {k t m L A B J : ℕ}
    (b : Input C H V G D k t m L A B J)

include b

theorem few (X : Finset α) : #{x ∈ X | B < degree D x} < m := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le B)
  exact (Nat.mul_le_mul_left _ (Nat.le_succ B)).trans_lt
    ((high_degree_count X b.missing B).trans_lt b.average)

theorem weak_count : #(H \ strong G H A) < m := by
  have hx : H \ strong G H A ⊆ H.filter fun x => B-1 < degree D x := by
    intro x hx
    obtain ⟨hh, h⟩ := mem_sdiff.mp hx
    have hle : #(links G H x) ≤ A :=
      le_of_not_gt fun h' => h (mem_filter.mpr ⟨hh, h'⟩)
    have := b.rich x hh
    have := b.separation
    have := b.positive
    have := b.cutoff
    exact mem_filter.mpr ⟨hh, by omega⟩
  have hb := b.cutoff
  have ha := b.positive
  have hc := (high_degree_count H b.missing (B-1)).trans_lt b.average
  rw [Nat.sub_add_cancel (by omega : 1 ≤ B)] at hc
  exact (card_le_card hx).trans_lt (lt_of_mul_lt_mul_right hc (Nat.zero_le _))

theorem weak_degree (hne : (H \ strong G H A).Nonempty) {v : α} (hv : v ∈ H ∪ V) :
    degree (avoid G (strong G H A)) v ≤ 2*A := by
  let Q := strong G H A
  let W := H \ Q
  let R := avoid G Q
  let X := R.filter fun e => v ∈ e
  let T := W.erase v
  have h1 : #(X.filter fun e => ¬Disjoint e T) ≤ #T*J := by
    apply le_trans (card_le_sum_degrees_of_hitting_set (T := T)
      (fun _ he => not_disjoint_iff.mp (mem_filter.mp he).2))
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have hxe := mem_erase.mp hx
    apply le_trans _ (b.codeg v (mem_union_right _ hv) x
      (mem_union_right _ (mem_union_left _ (mem_sdiff.mp hxe.2).1)) hxe.1.symm)
    apply card_le_card
    intro e he
    obtain ⟨he, hx⟩ := mem_filter.mp he
    obtain ⟨he, _⟩ := mem_filter.mp he
    obtain ⟨he, hv⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, hv, hx⟩
  have h2 : #(X.filter fun e => Disjoint e T) ≤ A := by
    have hh (e) (he : e ∈ X.filter fun e => Disjoint e T) :
        e ∈ G ∧ v ∈ e ∧ e ∩ H ⊆ {v} := by
      obtain ⟨he, hd⟩ := mem_filter.mp he
      obtain ⟨he, hev⟩ := mem_filter.mp he
      obtain ⟨he, hq⟩ := mem_filter.mp he
      refine ⟨he, hev, fun x hx => mem_singleton.mpr ?_⟩
      by_contra h
      obtain ⟨hxe,hxh⟩ := mem_inter.mp hx
      exact disjoint_left.mp hd hxe (mem_erase.mpr ⟨h, mem_sdiff.mpr
        ⟨hxh, fun hxq => disjoint_left.mp hq hxe hxq⟩⟩)
    rcases mem_union.mp hv with hv | hv
    · by_cases hq : v ∈ Q
      · have hem : X = ∅ := eq_empty_of_forall_notMem fun e he =>
          disjoint_left.mp (mem_filter.mp (mem_filter.mp he).1).2 (mem_filter.mp he).2 hq
        simp [hem]
      have hl : #(links G H v) ≤ A := le_of_not_gt fun h => hq (mem_filter.mpr ⟨hv, h⟩)
      apply le_trans _ hl
      exact card_le_card fun e he => mem_filter.mpr ⟨(hh e he).1, Subset.antisymm
        (hh e he).2.2 (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hh e he).2.1, hv⟩))⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxh, hxq⟩ := mem_sdiff.mp hx
      have hl : #(links G H x) ≤ A := le_of_not_gt fun h => hxq (mem_filter.mpr ⟨hxh,h⟩)
      apply le_trans _ ((b.order x hxh v hv).trans hl)
      apply card_le_card
      intro e he
      obtain ⟨h, hev, hs⟩ := hh e he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h, disjoint_left.mpr ?_⟩, hev⟩
      intro y hy hyh
      have heq := mem_singleton.mp (hs (mem_inter.mpr ⟨hy, hyh⟩))
      exact disjoint_left.mp b.dis (heq ▸ hyh) hv
  have h3 : #T*J ≤ A := by
    have hle : #T ≤ m := (card_le_card (erase_subset ..)).trans b.weak_count.le
    exact (Nat.mul_le_mul_right J (hle.trans ((show m ≤ 2*m by omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))))).trans b.room
  have h4 := card_filter_add_card_filter_not (s := X) (fun e => Disjoint e T)
  change #X ≤ 2*A
  omega

end Input
end FixK.Star
