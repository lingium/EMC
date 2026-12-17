module

public import FixT.ThreeFourth

/-!
# Three-colour base of the induction

Once the other head is removed, a positive amount of first-degree energy
remains. Priority bounds the remaining coefficients by the current head,
up to a small negative contribution. The fourth-moment shortfall forces
both heads to have almost full links. All estimates are on a finite ground.
-/

@[expose] public section
open Finset LargeKT
namespace FixT.Three
noncomputable section

variable {V H : Edge} {T : Table} {i j l : ℕ} {r : ℝ}

private theorem Near.head_compare (h : Near r V T)
    (hp : Protected 3 V ({i,j}:Edge) T) (hl : l ∈ V.erase j) :
    linB V T l ^ 2 ≤ linB V T i ^ 2 + r := by
  obtain ⟨hne,hl⟩ := mem_erase.mp hl
  by_cases he : i = l
  · subst l; exact le_add_of_nonneg_right h.pos.le
  have hi : i ∈ V := hp.sub (mem_insert_self ..)
  have hprio := hp.headB i (mem_insert_self ..) l hl (by simp [Ne.symm he,hne])
  have hle : 2*skew*linB V T l ≤ 2*skew*linB V T i := by
    rw [link_coeff hl,link_coeff hi]
    linarith only [priority_link hi hl he hprio]
  rcases le_total (2*skew*linB V T l) 0 with hneg | hpos
  · have hh : (2*skew*linB V T l)^2 ≤ r^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonpos hneg,abs_of_pos h.pos]
      exact neg_le.mp (h.coord hl).1
    rw [linked_square] at hh
    linarith only [hh,h.tiny,h.pos,sq_nonneg (linB V T i)]
  · have hh := pow_le_pow_left₀ hpos hle 2
    rw [linked_square,linked_square] at hh
    linarith only [hh,h.pos]

theorem Near.head_weight (h : Near r V T) (hp : Protected 3 V ({i,j}:Edge) T) :
    8/81 - 1400*r ≤ linB V T i^2 := by
  have hj : j ∈ V := hp.sub (by simp)
  have hmass : 1/14 ≤ ∑ l ∈ V.erase j, linB V T l ^ 2 := by
    rw [sum_erase_eq_sub hj]
    change 1/14 ≤ firstWt V T - _
    linarith only [h.first_lower,h.coord_sq hj,h.small]
  have hgap : (∑ l ∈ V.erase j, linB V T l ^ 2) * (8/81 - linB V T i^2) ≤ 100*r := by
    rw [sum_mul]
    refine le_trans (sum_le_sum fun l hl => ?_) (le_trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset j V) (fun l hl _ =>
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h.coord_sq hl)))) h.shortfall)
    exact mul_le_mul_of_nonneg_left (by linarith only [h.head_compare hp hl]) (sq_nonneg _)
  by_cases ha : 0 ≤ 8/81 - linB V T i^2
  · linarith only [hgap,mul_le_mul_of_nonneg_right hmass ha]
  · linarith only [ha,h.pos]

theorem Near.head_link (h : Near r V T) (hp : Protected 3 V ({i,j}:Edge) T) :
    1 - 7001*r ≤ linkB V T i := by
  have hi : i ∈ V := hp.sub (mem_insert_self ..)
  have hl : 2/5 ≤ 4/9 + 2*skew*linB V T i := by
    linarith only [(h.coord hi).1,h.small]
  have hu : 4/9 - 2*skew*linB V T i ≤ 7000*r := by
    by_cases hh : 0 ≤ 4/9 - 2*skew*linB V T i
    · linarith only [mul_le_mul_of_nonneg_right hl hh,linked_square V T i,h.head_weight hp]
    · linarith only [hh,h.pos]
  linarith only [hu,(abs_le.mp h.mass_bounds.1).1,link_coeff hi T]

theorem Near.away (h : Near r V T) (hp : Protected 3 V H T) :
    prob 3 V (fun A => T.B A ∧ Disjoint A H) ≤ 5000*r := by
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp hp.size
  have hp' : Protected 3 V ({j,i}:Edge) T := by rw [pair_comm]; exact hp
  have hi := hp.sub (mem_insert_self ..)
  have hj := hp'.sub (mem_insert_self ..)
  exact (away_bound hi hj hne T).trans
    (by linarith only [(abs_le.mp h.mass_bounds.1).2,h.head_link hp,h.head_link hp',h.pos])

theorem stable : Stable 3 := by
  intro ε hε
  let r := min (1/1000 : ℝ) (ε/5000)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r^2/1000000,by positivity,?_⟩
  intro V H T hp hv hm
  rw [show x 3 = 5/9 by norm_num [x,q]] at hv
  have hn : Near r V T := ⟨hp.toStandard,hr,min_le_left ..,hv,hm⟩
  exact (hn.away hp).trans (by linarith only [show r ≤ ε/5000 from min_le_right ..])

theorem extension_three : Extension 3 := extension_of_upper_stable upper stable

theorem strip_three : Strip 3 := strip_of_upper_stable (by decide) upper stable

end
end FixT.Three
