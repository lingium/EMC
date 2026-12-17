module

public import Common.Families

/-! Prefix allocation and complete roots, Sections 2 and 3 of the main text. -/

@[expose] public section

open Finset

namespace LargeKT

variable {n k t : ℕ} {F : Family} {E H : Edge}

/-- Move vertices in increasing order, leaving the already assigned set fixed. -/
private theorem move_left (hs : Shifted F) (f : ℕ → ℕ) (h : E ∪ H ∈ F)
    (hf : Set.InjOn f E) (hle : ∀ x ∈ E, f x ≤ x)
    (hH : ∀ x ∈ E, x ∉ H ∧ f x ∉ H) : E.image f ∪ H ∈ F := by
  induction E using Finset.induction_on_min generalizing H with
  | empty => simpa using h
  | insert a s ha ih =>
    have h0 : a ∉ s := fun h' => (ha a h').false
    have h1 := hH a (mem_insert_self ..)
    have h2 := hle a (mem_insert_self ..)
    rw [insert_union] at h
    have hm : insert (f a) (s ∪ H) ∈ F := by
      rcases h2.eq_or_lt with he | hlt
      · rwa [he]
      have ha' : a ∉ s ∪ H := by simp [h0, h1.1]
      have hfa : f a ∉ s := fun h' => (ha (f a) h').not_ge h2
      have m := hs h hlt (by simp [hlt.ne, hfa, h1.2]) (mem_insert_self ..)
      rwa [erase_insert ha'] at m
    rw [image_insert, insert_union, ← union_insert]
    rw [← union_insert] at hm
    apply ih hm (hf.mono (coe_subset.mpr (subset_insert ..)))
      (fun x hx => hle x (mem_insert_of_mem hx))
    intro x hx
    obtain ⟨hxH, hfxH⟩ := hH x (mem_insert_of_mem hx)
    have hxne : x ≠ f a := ne_of_gt (h2.trans_lt (ha x hx))
    have hfxne : f x ≠ f a := fun he =>
      (ha x hx).ne' (hf (mem_insert_of_mem hx) (mem_insert_self ..) he)
    simp [hxne, hfxne, hxH, hfxH]

theorem Shifted.image_mem (hs : Shifted F) (h : E ∈ F) (f : ℕ → ℕ)
    (hf : Set.InjOn f E) (hle : ∀ x ∈ E, f x ≤ x) : E.image f ∈ F := by
  simpa using move_left (H := ∅) hs f (by simpa using h) hf hle (by simp)

/-- Each occurrence has its own row label, even when rows repeat. Hall's condition
follows from the capacity at the size of the union of the allowed prefixes. -/
theorem prefix_allocation_colored (F : Fin t → Family) (hs : ∀ i, Shifted (F i))
    (A : Fin t → Edge) (hA : ∀ i, A i ∈ F i)
    (hcap : ∀ x : ℕ, ∑ i, #(A i ∩ range x) ≤ x) :
    ∃ B : Fin t → Edge, (∀ i, B i ∈ F i) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) := by
  classical
  let P := univ.sigma (α := fun _ : Fin t => ℕ) A
  let allowed : P → Edge := fun p => range (p.val.snd + 1)
  have hc : ∀ s : Finset P, #s ≤ #(s.biUnion allowed) := by
    intro s
    let m := #(s.biUnion allowed)
    have hsub : ∀ p ∈ s, p.val.snd < m := by
      intro p hp
      have h : allowed p ⊆ s.biUnion allowed := subset_biUnion_of_mem allowed hp
      simpa [allowed, m, Nat.succ_le_iff] using card_le_card h
    calc
      #s ≤ #(univ.sigma (α := fun _ : Fin t => ℕ) (fun i => A i ∩ range m)) := by
        apply card_le_card_of_injOn (fun p : P => p.val) _ Subtype.val_injective.injOn
        intro p hp
        exact mem_sigma.mpr ⟨mem_univ _, mem_inter.mpr
          ⟨(mem_sigma.mp p.property).2, mem_range.mpr (hsub p hp)⟩⟩
      _ = ∑ i, #(A i ∩ range m) := card_sigma ..
      _ ≤ m := hcap m
  obtain ⟨g, hg, hle⟩ := (all_card_le_biUnion_card_iff_existsInjective' allowed).mp hc
  let f (i : Fin t) (a : ℕ) : ℕ :=
    if h : a ∈ A i then g ⟨⟨i, a⟩, mem_sigma.mpr ⟨mem_univ _, h⟩⟩ else a
  have hinj : ∀ {i j a b}, a ∈ A i → b ∈ A j → f i a = f j b → i = j ∧ a = b := by
    intro i j a b ha hb he
    simp only [f, dite_eq_left ha, dite_eq_left hb] at he
    have he' := congrArg Subtype.val (hg he)
    exact ⟨congrArg Sigma.fst he', congrArg (fun q : Σ _ : Fin t, ℕ => q.snd) he'⟩
  refine ⟨fun i => (A i).image (f i), fun i => (hs i).image_mem (hA i) (f i) ?_ ?_, ?_⟩
  · exact fun _ ha _ hb he => (hinj ha hb he).2
  · intro a ha
    simp only [f, dite_eq_left ha]
    exact Nat.le_of_lt_succ (mem_range.mp
      (hle ⟨⟨i, a⟩, mem_sigma.mpr ⟨mem_univ _, ha⟩⟩))
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hxi
    obtain ⟨b, hb, he⟩ := mem_image.mp hxj
    exact hij (hinj ha hb he.symm).1

theorem prefix_allocation (hs : Shifted F) (A : Fin t → Edge) (hA : ∀ i, A i ∈ F)
    (hcap : ∀ x : ℕ, ∑ i, #(A i ∩ range x) ≤ x) : HasMatching F t :=
  prefix_allocation_colored (fun _ => F) (fun _ => hs) A hA hcap

/-- Only the prefixes up to kt - 1 impose constraints. -/
theorem prefix_allocation_core (hF : F ⊆ slice n k) (hs : Shifted F)
    (A : Fin t → Edge) (hA : ∀ i, A i ∈ F)
    (hcap : ∀ x ≤ k * t - 1, ∑ i, #(A i ∩ range x) ≤ x) : HasMatching F t := by
  apply prefix_allocation hs A hA
  intro x
  by_cases hx : x ≤ k * t - 1
  · exact hcap x hx
  calc
    _ ≤ ∑ _ : Fin t, k := sum_le_sum fun i _ =>
      (card_le_card (inter_subset_left ..)).trans_eq (mem_slice.mp (hF (hA i))).2
    _ = k * t := by simp [Nat.mul_comm]
    _ ≤ x := by omega

/-- In a matching created by adding a missing edge, replace it by the original edge.
This cannot increase any constrained prefix count. -/
theorem complete_root (hF : F ⊆ slice n k) (hs : Shifted F) (hm : Saturated F n k t)
    (hfree : ¬ HasMatching F t) (hE : E ∈ F) :
    FullRoot F n k (E ∩ range (k * t - 1)) := by
  classical
  intro B hB hsub
  by_contra hmiss
  obtain ⟨A, hA, hd⟩ := hm hB hmiss
  let C := fun i => if A i = B then E else A i
  apply hfree
  apply prefix_allocation_core hF hs C
  · intro i
    unfold C
    split
    · exact hE
    · exact (mem_insert.mp (hA i)).resolve_left ‹A i ≠ B›
  intro x hx
  apply le_trans _ (matching_capacity hd x)
  apply sum_le_sum
  intro i _
  unfold C
  split
  · rename_i he
    rw [he]
    exact card_le_card (fun a ha => mem_inter.mpr
      ⟨hsub (inter_subset_inter_left (range_mono hx) ha), (mem_inter.mp ha).2⟩)
  · exact le_rfl

end LargeKT
