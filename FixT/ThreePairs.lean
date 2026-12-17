module

public import FixT.ThreeZero

/-! Double-counting Fourier supports and the cubic remainder in the pair equation. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

variable {V S : Edge} {T : Table} {r : ℝ}

/-- Each support of size k+1 is reached by deleting one of its k+1 points. -/
theorem extensions_sum (V : Edge) (k : ℕ) (f : Edge → ℝ) :
    ∑ S ∈ V.powersetCard k, ∑ i ∈ V \ S, f (insert i S) =
      (↑(k+1:ℕ) : ℝ) * ∑ S ∈ V.powersetCard (k+1), f S := by
  have he (i : ℕ) (hi : i ∈ V) :
      ∑ S ∈ V.powersetCard k, (if i ∉ S then f (insert i S) else 0) =
      ∑ S ∈ V.powersetCard (k+1), if i ∈ S then f S else 0 := by
    rw [← sum_filter,← sum_filter]
    refine sum_bij' (fun S _ => insert i S) (fun S _ => S.erase i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hs
      obtain ⟨hs,hiS⟩ := mem_filter.mp hs
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi hs, by
        rw [card_insert_of_notMem hiS,hc]⟩,mem_insert_self ..⟩
    · intro S hs
      obtain ⟨hs,hiS⟩ := mem_filter.mp hs
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans hs, by
        rw [card_erase_of_mem hiS,hc,Nat.add_sub_cancel]⟩,notMem_erase _ _⟩
    · exact fun _ hs => erase_insert (mem_filter.mp hs).2
    · exact fun _ hs => insert_erase (mem_filter.mp hs).2
  have hv (S : Edge) : V \ S = V.filter (fun i => i ∉ S) := by ext; simp
  simp_rw [hv,sum_filter]
  rw [sum_comm,sum_congr rfl he,sum_comm,mul_sum]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,hc]

theorem pairs_energy (V : Edge) (f : ℕ → ℝ) :
    ∑ S ∈ V.powersetCard 2, 4*(∏ i ∈ S, f i)^2 =
      2*((∑ i ∈ V, f i^2)^2 - ∑ i ∈ V, f i^4) := by
  have hh := extensions_sum V 1 (fun S => (∏ i ∈ S, f i)^2)
  have hsub : V.powersetCard 1 = V.image singleton := by
    ext S
    rw [mem_powersetCard,mem_image]
    constructor
    · rintro ⟨hs,hc⟩
      obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      exact ⟨i,singleton_subset_iff.mp hs,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      simp [hi]
  rw [hsub,sum_image (by intro x _ y _ he; exact singleton_injective he)] at hh
  have he (i : ℕ) (hi : i ∈ V) :
      ∑ j ∈ V \ ({i}:Edge), (∏ l ∈ insert j ({i}:Edge), f l)^2 =
        (∑ j ∈ V, f j^2) * f i^2 - f i^4 := by
    rw [sdiff_singleton_eq_erase]
    calc
      _ = ∑ j ∈ V.erase i, f j ^ 2 * f i^2 := by
        refine sum_congr rfl fun j hj => ?_
        rw [prod_insert (by simp [(mem_erase.mp hj).1]),prod_singleton,mul_pow]
      _ = _ := by rw [← sum_mul,sum_erase_eq_sub hi]; ring
  rw [sum_congr rfl he,sum_sub_distrib,← mul_sum] at hh
  norm_num only [Nat.cast_add,Nat.cast_one,show (1+1 : ℕ) = 2 by decide] at hh
  rw [← mul_sum]
  linarith only [hh]

theorem Near.triples (h : Near r V T) :
    ∑ S ∈ V.powersetCard 2, triple V T S ^ 2 ≤ 3*r^2 := by
  have hw : firstWt V T ≤ 1 := by linarith only [h.small, (abs_le.mp h.weights.1).2]
  have ht : ∑ S ∈ V.powersetCard 3, cb V T S ^ 2 ≤ r^2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) h.tail
    intro S hs
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr hs,hc.ge⟩
  calc
    _ ≤ ∑ S ∈ V.powersetCard 2, ∑ i ∈ V \ S, cb V T (insert i S)^2 := by
      apply sum_le_sum
      intro S _
      have h₁ : ∑ i ∈ V \ S, linB V T i ^ 2 ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (sdiff_subset ..) (fun _ _ _ => sq_nonneg _)).trans hw
      exact (sum_mul_sq_le_sq_mul_sq _ (linB V T) (fun i => cb V T (insert i S))).trans
        (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) h₁)
    _ = 3 * ∑ S ∈ V.powersetCard 3, cb V T S ^ 2 := by
      simpa using extensions_sum V 2 (fun S => cb V T S^2)
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by norm_num)

end
end FixT.Three
