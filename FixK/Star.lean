module

public import FixK.StarScale

/-! A critical obstruction cannot approach the initial star at fixed rank. -/

@[expose] public section

open Finset LargeKT SharpTailMatching.Matching

namespace FixK.Star

noncomputable section

def distance (k P : ℕ) : ℝ := 1 / (4 * (denom k : ℝ) * scale k P * (k+1 : ℝ)^(k+1))

theorem distance_pos (k P : ℕ) : 0 < distance k P := by
  have := denom_pos k
  have := scale_pos k P
  unfold distance
  positivity

variable {P : ℕ} (s : System)

def missing := colored univ fun i => holes s.b.n s.k s.t (s.b.F i)

theorem star_excess (i : Fin s.t) : LargeKT.star s.b.n s.k s.t < #(s.b.F i) := by
  rw [s.b.size]
  exact Nat.lt_succ_of_le (le_max_right ..)

theorem small_defect (ht : scale s.k P + denom s.k ≤ s.t)
    (h : s.outsideStar < distance s.k P) :
    (s.k+1) * #(missing s) < (s.t / scale s.k P) * (s.t^s.k / denom s.k) := by
  have hk := s.b.hk
  have ht' := s.b.ht
  have hkn := (Nat.le_mul_of_pos_right s.k (by omega : 0 < s.t)).trans s.b.hn
  have htn := (Nat.le_mul_of_pos_left s.t (by omega : 0 < s.k)).trans s.b.hn
  have hpos := Nat.choose_pos hkn
  have hd := denom_pos s.k
  have hs := scale_pos s.k P
  let T := fun i => tail s.b.n s.k (heads s.t) (s.b.F i)
  have hcount : #(missing s) ≤ ∑ i, #(T i) := by
    rw [missing,card_colored]
    exact sum_le_sum fun i _ => hole_count (by omega) (s.b.uniform i) (star_excess s i)
  have hid : s.outsideStar = (↑(∑ i, #(T i)) : ℝ) / (s.b.n.choose s.k * (s.t : ℝ)) := by
    unfold System.outsideStar System.mean mass
    have hsub (i) : T i ⊆ slice s.b.n s.k := inter_subset_right.trans (s.b.uniform i)
    change (∑ i, (#(slice s.b.n s.k ∩ T i) : ℝ) / #(slice s.b.n s.k)) / s.t = _
    simp_rw [fun i => inter_eq_right.mpr (hsub i), card_slice]
    rw [← Finset.sum_div, div_div, Nat.cast_sum]
  rw [hid, distance, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h
  have ha : (∑ i, #(T i)) * (4*denom s.k*scale s.k P*(s.k+1)^(s.k+1)) <
      s.b.n.choose s.k * s.t := by exact_mod_cast h
  have hu : s.b.n.choose s.k ≤ (s.k+1)^s.k * (2*denom s.k*(s.t^s.k / denom s.k)) := by
    apply ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left s.upper_size _)).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (lower hk ht).2
  have hb := (Nat.mul_le_mul_right _ hcount).trans_lt
    (ha.trans_le (Nat.mul_le_mul hu (large ht).2.2.2))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4*denom s.k*scale s.k P*(s.k+1)^s.k))
  rw [pow_succ] at hb
  convert hb using 1 <;> ring

theorem no_close (hp : 0 < P) (ht : scale s.k P + denom s.k ≤ s.t)
    (hslack : s.t ≤ P*(s.b.n - s.k*s.t)) : distance s.k P ≤ s.outsideStar := by
  by_contra! h
  have hk := s.b.hk
  have ht' := s.b.ht
  have htn := (Nat.le_mul_of_pos_left s.t (by omega : 0 < s.k)).trans s.b.hn
  have htn' : s.t-1 ≤ s.b.n := by omega
  have hL := link_scale hk ht' s.b.hn
  have hG := colored_ground (C := univ) (fun i _ => s.b.uniform i)
  have hU := colored_uniform (C := univ) (fun i _ => s.b.uniform i)
  obtain ⟨hm,hsmall,hbig,_⟩ := large ht
  let A := s.t^s.k / denom s.k
  have hi : Input (colors s.t) (vertices s.t (heads s.t)) (vertices s.t (outer s.b.n s.t))
      (colored univ s.b.F) (missing s) s.k s.t (s.t / scale s.k P)
      ((s.b.n-(s.t-1)).choose (s.k-1)) A A ((s.b.n+s.t)^(s.k-1)) := by
    refine ⟨hk,hbig,hm,hsmall,?_,?_,?_,?_,?_,?_,hU,one_color,full htn' s.b.F,?_,
      small_defect s ht h,?_,room hk s.upper_size,hL,(lower hk ht).1,le_rfl,?_,grid ht,
      ?_,?_,?_,?_⟩
    · rw [colors,card_image_of_injective _ Sum.inl_injective,card_fin]
    · rw [vertices,card_image_of_injective _ Sum.inr_injective,heads,card_range]
    · rw [vertices,card_image_of_injective _ Sum.inr_injective,outer,heads,
        tail_ground_card (range_mono htn'),card_range]
      exact space hk ht' hp hslack s.b.hn
    · apply disjoint_left.mpr
      intro y hy hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      obtain ⟨w,hw,heq⟩ := mem_image.mp hz
      exact (mem_sdiff.mp hw).2 ((Sum.inr.inj heq).symm ▸ hv)
    · rw [ground_union htn']; exact disjoint_ground ..
    · rw [ground_union htn']; exact hG
    · exact colored_uniform (V := range s.b.n) fun _ _ =>
        sdiff_subset.trans sdiff_subset
    · rw [ground_union htn']
      intro v hv w hw hne
      have hc := codegree_le_choose hG hU hv hw hne
      rw [card_union_of_disjoint (disjoint_ground ..),card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective,card_fin,card_range,
        show s.k+1-2 = s.k-1 by omega] at hc
      exact hc.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
    · rw [← two_mul]
      exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ 4*(s.k+1))).trans hL
    · intro x hx
      obtain ⟨x,hxh,rfl⟩ := mem_image.mp hx
      exact rich (by omega) htn' s.b.F x hxh
    · intro x hx v hv
      obtain ⟨x,hxh,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hvv,rfl⟩ := mem_image.mp hv
      exact order s.b.uniform s.b.shifted x hxh v hvv
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [missing,avoid_eq s.b.uniform,color_degree hi,color_degree hi]
      exact hole_count htn' (s.b.uniform i) (star_excess s i)
    · intro Q hQ i hi
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact supply htn' (by omega) s.b.uniform (star_excess s) Q hQ i
  obtain ⟨M,hM,hm,hsize⟩ := hi.matching
  obtain ⟨E,he,hd⟩ := rainbow_of_colored hM hm (hsize.trans (card_fin _).symm)
  exact s.b.free ⟨E,fun i => he i (mem_univ _),fun _ _ h => hd _ (mem_univ _) _ (mem_univ _) h⟩

end
end FixK.Star
