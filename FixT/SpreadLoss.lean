module

public import FixT.SpreadBasic

/-! Section losses and the deficit of the normalized head coefficients. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology FixT.Trunc
namespace FixT.Spread
noncomputable section

variable {s : ℕ} {V H : Edge} {T : Table}

def off (T : Table) (s : ℕ) (H : Edge) (A : Edge) :=
  bern (p (s+1)) H (fun D => if D = ∅ then 0 else 1-T.F (s+1) (A ∪ D))

def tail (T : Table) (s : ℕ) (H : Edge) (A : Edge) := off T s H A / baseMass s

theorem split_empty (z : ℝ) (H : Edge) (f : Edge → ℝ) :
    bern z H f = (1-z)^#H * f ∅ +
      bern z H (fun D => if D = ∅ then 0 else f D) := by
  unfold bern
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset H)),
    ← add_sum_erase _ (fun D => LargeKT.Bridge.weight z H D*(if D=∅ then 0 else f D))
      (mem_powerset.mpr (empty_subset H))]
  simp only [LargeKT.Bridge.weight,card_empty,pow_zero,tsub_zero,one_mul,ite_true,mul_zero,zero_add]
  congr 1
  exact sum_congr rfl fun D hd => by rw [ite_eq_right (mem_erase.mp hd).1]

theorem empty_weight (hs : 3 ≤ s) (hh : #H = s) :
    (1-p (s+1))^#H = baseMass s := by
  rw [hh,baseMass,show 1-p (s+1)=q (s+1) by linarith [(probs (by omega : 3 ≤ s+1)).2.2]]

theorem defect_eq (s : ℕ) (T : Table) (A : Edge) :
    defect s T A = 1-T.F (s+1) A := by
  change baseMass s*(1-T.J (s+1) A) = _
  rw [Table.F,← mass_id];ring

theorem average_head (hs : 3 ≤ s) (hh : #H = s) (T : Table) (A : Edge) :
    bern (p (s+1)) H (fun D => T.F (s+1) (A ∪ D)) =
      x (s+1) + baseMass s*(T.F (s+1) A-tail T s H A) := by
  have he := split_empty (p (s+1)) H (fun D => 1-T.F (s+1) (A ∪ D))
  rw [bern_sub,bern_one,union_empty,empty_weight hs hh] at he
  rw [tail,mul_sub,mul_div_cancel₀ _ (LogComparison.group_pos hs).2.ne']
  unfold off
  linarith only [he,mass_id s]

theorem tail_mean (hs : 3 ≤ s) (hH : H ⊆ V) (hh : #H = s) (T : Table) :
    bern (p (s+1)) (V \ H) (tail T s H) = bern (p (s+1)) (V \ H) (T.F (s+1)) +
      (x (s+1)-T.value (s+1) V)/baseMass s := by
  have he := split_bern (show Disjoint (V \ H) H from disjoint_sdiff_self_left)
    (p (s+1)) (T.F (s+1))
  rw [sdiff_union_of_subset hH,T.F_mean (by omega)] at he
  simp_rw [average_head hs hh,bern_add,bern_const,bern_mul,bern_sub] at he
  have hp := (LogComparison.group_pos hs).2
  field_simp
  linarith only [he]

theorem hit_mean {i : ℕ} (hi : i ∈ V) (s : ℕ) (T : Table) :
    bern (p (s+1)) V (fun A => flag (i ∈ A)*defect s T A) = p (s+1)*lossMean s V T i := by
  conv_lhs => rw [← insert_erase hi,bern_insert (notMem_erase _ _)]
  rw [lossMean,← bern_mul]
  apply bern_congr
  intro A ha
  rw [flag_not _ (notMem_mono ha (notMem_erase _ _)),zero_mul,mul_zero,zero_add,
    flag_of _ (mem_insert_self ..),one_mul]
  rfl

theorem touch_loss (hs : 3 ≤ s) (hH : H ⊆ V) (_hh : #H = s) (T : Table) :
    baseMass s * bern (p (s+1)) (V \ H) (tail T s H) ≤
      p (s+1) * ∑ i ∈ H, lossMean s V T i := by
  let F := fun A : Edge => if Disjoint A H then 0 else defect s T A
  have heq : baseMass s * bern (p (s+1)) (V \ H) (tail T s H) = bern (p (s+1)) V F := by
    rw [← bern_mul]
    conv_rhs => rw [← sdiff_union_of_subset hH,split_bern disjoint_sdiff_self_left]
    apply bern_congr
    intro A ha
    rw [tail,mul_div_cancel₀ _ (LogComparison.group_pos hs).2.ne']
    apply bern_congr
    intro D hd
    have hdis : Disjoint (A ∪ D) H ↔ D = ∅ := by
      rw [disjoint_union_left]
      constructor
      · exact fun h => (inter_eq_left.mpr hd).symm.trans (disjoint_iff_inter_eq_empty.mp h.2)
      · rintro rfl
        exact ⟨disjoint_sdiff_self_left.mono_left ha,by simp⟩
    simp only [F,hdis,defect_eq]
  rw [heq,mul_sum,sum_congr rfl (fun i hi => (hit_mean (hH hi) s T).symm),
    ← bern_sum (p (s+1)) V H (fun i A => flag (i ∈ A)*defect s T A)]
  obtain ⟨hz,hz',_⟩ := conditional_bias hs
  apply bern_le hz.le hz'.le
  intro A _
  have hd : 0 ≤ defect s T A := by
    rw [defect_eq];exact sub_nonneg.mpr (T.F_bounds (by omega) A).2
  unfold F
  rw [← sum_mul]
  split
  · exact mul_nonneg (sum_nonneg fun _ _ => flag_nonneg _) hd
  rename_i hi
  obtain ⟨i,hiA,hiH⟩ := not_disjoint_iff.mp hi
  exact le_mul_of_one_le_left hd ((flag_of _ hiA).ge.trans
    (single_le_sum (f := fun j => flag (j ∈ A)) (fun _ _ => flag_nonneg _) hiH))

theorem deficit_sum (hs : 3 ≤ s) (h : Standard (s+1) V T)
    (hH : H ⊆ V) (hh : #H = s) (hm : 1-T.meanJ s V ≤ Trunc.unit s) :
    (1+p s)*retained s*bern (p (s+1)) (V \ H) (tail T s H) ≤
      p s*Trunc.unit s * ∑ i ∈ H, (1-weights T s V (Trunc.unit s) i) := by
  let g := p s
  let c := 1-x s
  let U := Trunc.unit s
  let D := ∑ i ∈ H, (1-weights T s V U i)
  let a := bern (p (s+1)) (V \ H) (tail T s H)
  have hc : 0 < c := c_pos hs
  have hU : 0 < U := unit_pos hs
  have hg : 0 < g := (probs hs).1
  have h₁ : ∑ i ∈ H, lossMean s V T i ≤ c*U*D := by
    unfold D
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    apply (loss_upper hs (hH hi) h.nested).trans
    rw [mul_assoc,weights,mul_sub U,mul_one,mul_inv_cancel_left₀ hU.ne']
    exact mul_le_mul_of_nonneg_left (sub_le_sub hm le_rfl) hc.le
  have ht : baseMass s*a ≤ p (s+1)*(c*U*D) :=
    (touch_loss hs hH hh T).trans (mul_le_mul_of_nonneg_left h₁ (conditional_bias hs).1.le)
  have he : (1+g)*p (s+1) = g := by linarith only [(conditional_bias hs).2.2.1]
  have hc' : c*(1+odds s) = 1 := by unfold c;rw [odds,mul_add,mul_div_cancel₀ _ (c_pos hs).ne'];ring
  rw [retained_eq hs]
  change (1+g)*(baseMass s*(1+odds s))*a ≤ g*U*D
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+g by positivity),
    congrArg (fun t => t*(1+g)*baseMass s*a) hc',congrArg (fun t => t*c*U*D) he]

end
end FixT.Spread

namespace FixT.Chain.Heads
open FixT.Spread
noncomputable section
variable {s : ℕ} {b : Chain s} (H : b.Heads)

def tailAt (n : ℕ) :=
  bern (p (s+1)) (b.V n \ H.H n) (Spread.tail (b.T n) s (H.H n))

theorem tail_limit (hs : 3 ≤ s) : Converges H.tailAt H.α := by
  have hh := H.mass.add ((b.value.const_sub (x (s+1))).div_const (baseMass s))
  rw [sub_self,zero_div,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [H.sub,H.size] with n hn hh
  exact (Spread.tail_mean hs hn hh _).symm

theorem deficit (hs : 3 ≤ s) (ha : b.a < 1/10) :
    ∀ᶠ n in along, 5/9 ≤ ∑ i ∈ H.H n, (1-b.normSlope n i) := by
  have hg := (probs hs).1
  have hU := unit_pos hs
  have hp : (1+p s)*p (s+1) = p s := by linarith only [(conditional_bias hs).2.2.1]
  have hc : 0 ≤ retained s := by
    rw [retained_eq hs]
    exact mul_nonneg (LogComparison.group_pos hs).2.le (LogComparison.group_pos hs).1.le
  have h₁ : p s*Trunc.unit s * (5/9) < (1+p s)*retained s*H.α := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 7) hU)).mp (retained_margin hs)
    linarith only [mul_lt_mul_of_pos_left h hg,
      mul_le_mul_of_nonneg_left H.lower (mul_nonneg (show 0 ≤ 1+p s by positivity) hc),
      congrArg (fun x => x*retained s) hp]
  have hlim := (H.tail_limit hs).const_mul ((1+p s)*retained s)
  filter_upwards [hlim.eventually_const_lt h₁,H.sub,H.size,b.mean_ready hs ha] with n hn hh hc hm
  exact le_of_mul_le_mul_left (hn.le.trans (deficit_sum hs (b.standard n) hh hc hm.2)) (mul_pos hg hU)

end
end FixT.Chain.Heads
