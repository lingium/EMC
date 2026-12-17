module

public import FixT.MergeLimit
public import FixT.SpreadInput

/-! Merge a positive and a negative coordinate, then restore their
original labels and prescribed directions. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section
variable {T U : Table} {V : Edge} {i j t : ℕ}

def swTable (T : Table) (i j : ℕ) : Table :=
  ⟨fun A => T.B (exchange i j A),fun A => T.K (exchange i j A)⟩

theorem exchange_sub (hi : i ∈ V) (hj : j ∈ V) {A : Edge} (ha : A ⊆ V) :
    exchange i j A ⊆ V := (map_subset_map.mpr ha).trans_eq (ground_swap hi hj)

theorem sw_legal (hl : T.Legal V t) (hi : i ∈ V) (hj : j ∈ V) :
    (swTable T i j).Legal V t := by
  intro A ha hd hb I hk
  have hh := hl (fun l => exchange i j (A l)) (fun l => exchange_sub hi hj (ha l))
    (fun _ _ hne => (disjoint_map _).mpr (hd hne)) hb I hk
  simpa only [exchange,card_map] using hh

theorem reverse_merge (hl : T.Legal V t) (hi : i ∈ V) (hj : j ∈ V)
    (hu : T.Up V i) : (T.merge j i).Legal (V.erase j) t := by
  have hs := sw_legal hl hi hj
  have hup : (swTable T i j).Up V j := by
    intro A ha
    have he : exchange i j (insert j A) = insert i (exchange i j A) := by
      simp [exchange,map_insert]
    simp only [swTable,he]
    exact hu _ (exchange_sub hi hj ha)
  have h := Table.Legal.merge (notMem_erase j V)
    (show (swTable T i j).Legal (insert j (V.erase j)) t by rwa [insert_erase hj])
    (by rwa [insert_erase hj]) i
  have he {A : Edge} (ha : A ⊆ V.erase j) :
      exchange i j (diagonal j i A) = diagonal j i A := by
    apply exchange_fixes
    have hh := notMem_mono ha (notMem_erase j V)
    by_cases h₀ : i ∈ A
    · simp [diagonal,h₀]
    simp [diagonal,h₀,hh]
  intro A ha hd hb I hk
  refine h A ha hd (fun l => ?_) I (fun l hl => ?_)
  · change T.B (exchange i j (diagonal j i (A l)))
    rw [he (ha l)]; exact hb l
  · change T.K (exchange i j (diagonal j i (A l)))
    rw [he (ha l)]; exact hk l hl

structure Oriented (t : ℕ) (V : Edge) (T U : Table) : Prop where
  legal : U.Legal V t
  nest : Below V U.K U.B
  inc : ∀ i ∈ V, T.Up V i → U.Up V i
  dec : ∀ i ∈ V, ¬T.Up V i → U.Down V i

def restore (U : Table) (i j : ℕ) := (U.merge j i).splitAt i j

theorem Standard.oriented (h : Standard t V T) : Oriented t V T T :=
  ⟨h.legal,h.nested,fun _ _ => id,fun i hi => (h.unate i hi).resolve_left⟩

theorem Oriented.restore (h : Oriented t V T U) (hi : i ∈ V) (hj : j ∈ V)
    (hu : T.Up V i) (hd : ¬T.Up V j) : Oriented t V T (FixT.restore U i j) := by
  have hij : i ≠ j := fun he => hd (he ▸ hu)
  have hiv := mem_erase.mpr ⟨hij,hi⟩
  have hnj := notMem_erase j V
  let D := U.merge j i
  have hD : Below (V.erase j) D.K D.B := by
    intro A ha
    have h₁ := diagonal_sub ha j i
    rw [insert_erase hj] at h₁
    exact h.nest _ h₁
  have hl := (reverse_merge h.legal hi hj (h.inc i hi hu)).splitAt hD hiv hnj
  have hn := hD.split hiv hnj
  rw [insert_erase hj] at hl hn
  refine ⟨hl,hn,?_,?_⟩
  · intro l hh he
    by_cases hli : l = i
    · subst l; exact D.split_up hij _
    have hlj : l ≠ j := fun hs => hd (hs ▸ he)
    have hup : D.Up (V.erase j) l := by
      intro A ha
      have h₁ := diagonal_sub ha j i
      rw [insert_erase hj] at h₁
      simp only [D,Table.merge,diagonal_insert hli]
      exact h.inc l hh he _ h₁
    have h₂ := hup.split hiv hnj hli hlj
    rwa [insert_erase hj] at h₂
  · intro l hh he
    by_cases hlj : l = j
    · subst l; exact D.split_down hij _
    have hli : l ≠ i := fun hs => he (hs.symm ▸ hu)
    have hdown : D.Down (V.erase j) l := by
      intro A ha
      have h₁ := diagonal_sub ha j i
      rw [insert_erase hj] at h₁
      simp only [D,Table.merge,diagonal_insert hli]
      exact h.dec l hh he _ h₁
    have h₂ := hdown.split hiv hnj hli hlj
    rwa [insert_erase hj] at h₂

theorem restore_gain (ht : 3 ≤ t) (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j)
    (U : Table) (c : ℝ) :
    bern (p t) V ((restore U i j).tilt c)-bern (p t) V (U.tilt c) =
      Cube.coeff (p t) V (U.tilt c) {i,j} := by
  let W := (V.erase j).erase i
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hi' := mem_erase.mpr ⟨hne,hi⟩
  have hjW : j ∉ W := notMem_mono (erase_subset ..) (notMem_erase j V)
  have hiW : i ∉ W := notMem_erase i (V.erase j)
  have he : insert i W = V.erase j := insert_erase hi'
  have he' : insert j (insert i W) = V := by rw [he,insert_erase hj]
  have hgain := merge_gain (z := p t) hjW hiW hne.symm (U.tilt c)
  have hcoeff := pair_coeff hp (by linarith) hjW hiW hne.symm (U.tilt c)
  rw [he',he] at hgain
  rw [he',← hgain,Finset.pair_comm] at hcoeff
  have hsplit := tilt_split hi' (notMem_erase j V) c (U.merge j i) t
  rw [insert_erase hj] at hsplit
  exact (congrArg (· - bern (p t) V (U.tilt c)) hsplit).trans hcoeff.symm

end
end FixT
