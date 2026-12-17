module

public import FixT.Extension

/-! An extra high row pays for one improvement on an intersecting family. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge
namespace FixT
noncomputable section

variable {T : Table} {X V : Edge} {s j : ℕ} {P : Edge → Prop}

def Intersects (V : Edge) (P : Edge → Prop) :=
  ∀ A ⊆ V, ∀ B ⊆ V, P A → P B → ¬ Disjoint A B

def Table.boundary (T : Table) (A : Edge) : Prop :=
  ¬T.B A ∧ ∃ i ∈ A, T.B (A.erase i)

def Table.upgrade (T : Table) (P : Edge → Prop) : Table :=
  ⟨fun Y => T.B Y ∨ (P Y ∧ T.boundary Y), fun Y => T.K Y ∨ (P Y ∧ T.B Y)⟩

theorem Table.upgrade_nested (hn : Below V T.K T.B) : Below V (T.upgrade P).K (T.upgrade P).B :=
  fun Y hy h => .inl (Or.elim h (hn Y hy) And.right)

theorem upgrade_cost (hn : Below V T.K T.B) {Y : Edge} (hy : Y ⊆ V)
    (hb : (T.upgrade P).B Y) :
    ∃ Z ⊆ Y, T.B Z ∧ (T.upgrade P).cost Y ≤ T.cost Z + bonus (P Y) := by
  by_cases h : T.B Y
  · refine ⟨Y,Subset.refl _,h,?_⟩
    unfold Table.cost Table.upgrade bonus
    dsimp only
    split_ifs <;> first | omega | tauto
  obtain ⟨hp,_,i,hi,hb'⟩ := Or.resolve_left hb h
  have hk : ¬ (T.upgrade P).K Y := fun h' => h ((Or.elim h' (hn Y hy) And.right))
  refine ⟨Y.erase i,erase_subset ..,hb',?_⟩
  rw [Table.cost,Table.cost,bonus_not hk,bonus_of hp]
  have := card_erase_add_one hi
  omega

theorem Table.Legal.upgrade (h : T.Legal V (s+1)) (hn : Below V T.K T.B)
    (hx : X ⊆ V) (hk : T.K X) (hp : Intersects (V \ X) P) :
    (T.upgrade P).Legal (V \ X) s := by
  classical
  rw [legal_iff_cost]
  intro A ha hd hb
  choose Z hz hpos hc using fun l => upgrade_cost hn ((ha l).trans (sdiff_subset ..)) (hb l)
  have hs := h.section_cost hx (hn X hx hk) Z (fun l => (hz l).trans (ha l))
    (fun i j hij => (hd hij).mono (hz i) (hz j)) hpos
  rw [bonus_of hk] at hs
  have hh : #(univ.filter fun i => P (A i)) ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    by_contra hne
    exact hp _ (ha i) _ (ha j) (mem_filter.mp hi).2 (mem_filter.mp hj).2 (hd hne)
  have hu := sum_le_sum (s := univ) (fun i _ => hc i)
  rw [sum_add_distrib] at hu
  have hbonus : ∑ i, bonus (P (A i)) ≤ 1 := by simpa [bonus,sum_boole] using hh
  omega

def odds (s : ℕ) := x s / (1-x s)

def Table.J (T : Table) (s : ℕ) (A : Edge) := flag (T.K A) - odds s * flag (T.zero A)

def Table.increment (T : Table) (s : ℕ) (A : Edge) :=
  flag (T.B A ∧ ¬T.K A) + odds s * flag (T.boundary A)

theorem Upper.mean_nonpos (hs : 3 ≤ s) (hu : Upper s)
    (h : T.Legal V s) (hn : Below V T.K T.B) : bern (p s) V (T.J s) ≤ 0 := by
  have hx : 0 < 1-x s := by
    obtain ⟨hp,hq,hpq⟩ := probs hs
    linarith [(phase_bounds hs).2]
  have hm := hu V T h hn
  unfold Table.value at hm
  unfold Table.J
  rw [bern_sub,bern_mul]
  change prob s V T.K - odds s * prob s V T.zero ≤ 0
  rw [Table.zero_mass,odds,div_mul_eq_mul_div,sub_nonpos,le_div_iff₀ hx]
  linarith

theorem Table.J_upgrade (hn : Below V T.K T.B) (s : ℕ) (P : Edge → Prop) (A : Edge)
    (ha : A ⊆ V) :
    (T.upgrade P).J s A = T.J s A + flag (P A) * T.increment s A := by
  have h := hn A ha
  have hb : T.boundary A → ¬T.B A := fun he => he.1
  unfold J increment zero upgrade
  dsimp only
  by_cases h₁ : T.B A
  · have hh : ¬T.boundary A := fun h' => hb h' h₁
    by_cases h₂ : T.K A <;> by_cases h₃ : P A <;> simp [flag,h₁,h₂,h₃,hh]
  · have h₂ := mt h h₁
    by_cases h₃ : P A <;> by_cases h₄ : T.boundary A <;> simp [flag,h₁,h₂,h₃,h₄]

theorem conditional_upgrade (hs : 3 ≤ s) (hu : Upper s)
    (h : T.Legal V (s+1)) (hn : Below V T.K T.B)
    (hx : X ⊆ V) (hk : T.K X) (hp : Intersects (V \ X) P) :
    bern (p s) (V \ X) (fun Y => flag (P Y) * T.increment s Y) ≤
      -Cube.disjointAvg (p s) V (T.J s) X := by
  have hh := hu.mean_nonpos hs (h.upgrade hn hx hk hp)
    (Table.upgrade_nested (fun Y hy => hn Y (hy.trans (sdiff_subset ..))))
  have he := bern_congr (p := p s) (U := V \ X)
    (fun A ha => Table.J_upgrade hn s P A (ha.trans (sdiff_subset ..)))
  rw [he,bern_add] at hh
  unfold Cube.disjointAvg
  linarith

end
end FixT
