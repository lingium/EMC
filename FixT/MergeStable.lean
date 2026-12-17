module

public import FixT.RowLoss

/-! An approximate extremizer inherits the squared mixed-derivative bound
directly. No reordering of the near-extremizer is needed. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT
noncomputable section
variable {s t i : ℕ} {T U : Table} {V I : Edge} {r : ℝ}

theorem Penalized.row_bound (ht : 3 ≤ t) (hr : 0 ≤ r) (h : Penalized t V T U r)
    (hi : i ∈ V) (hu : T.Up V i) (hs : I ⊆ V.erase i) (hd : ∀ j ∈ I, ¬T.Up V j) :
    ∑ j ∈ I, (max 0 (coeff (p t) V (T.tilt (odds t)) {i,j}))^2 ≤
      2*((1+odds t)^2*T.dist t V U)+2*(r/sd (p t))^2*(1+odds t)^2 := by
  obtain ⟨hp,hq,hpq⟩ := probs ht
  have hp' : p t < 1 := by linarith
  have hv := hs.trans (erase_subset ..)
  have h₁ := (coeff_subsum hp hp' (fun j => ({i,j}:Edge))
    (fun A => T.tilt (odds t) A - U.tilt (odds t) A)
    (fun _ hj => insert_subset hi (singleton_subset_iff.mpr (hv hj)))
    (pair_injective (notMem_mono hs (notMem_erase i V)))).trans (square_change ht T U V)
  have h₂ := (coeff_subsum hp hp' (fun j => ({j}:Edge)) (U.tilt (odds t))
    (fun _ hj => singleton_subset_iff.mpr (hv hj))
    (by intro j _ k _ he; simpa using he)).trans (tilt_bound_sq ht U V)
  have hh := sum_le_sum (s := I) fun j hj => h.coordinate ht hr hi (hv hj) hu (hd j hj)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))

theorem mixed_indices (hs : 3 ≤ s) (h : Standard (s+1) V T)
    (hi : i ∈ V) (hpos : 0 < Cube.slope (p (s+1)) V (T.J s) i) :
    T.Up V i := by
  rcases h.unate i hi with he | he
  · exact he
  · have hh : Cube.slope (p (s+1)) V (T.J s) i = -T.downSize s V i :=
      he.weight (by omega) _
    linarith only [hh,hpos,(T.downSize_bounds hs V i).1]

theorem Chain.merge_of_upper {b : Chain s} (hs : 3 ≤ s) (hu : Upper s) (ht : Upper (s+1))
    {δ : ℝ} (hδ : 0 < δ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in along, ∀ i ∈ b.V n,
      δ ≤ b.rawSlope n i → b.pairRow n i ≤ ε := by
  have ht' : 3 ≤ s+1 := by omega
  obtain ⟨hp,hq,hpq⟩ := probs ht'
  let z := p (s+1)
  let c := 1-x (s+1)
  let M := (1+odds (s+1))^2
  have hc : 0 < c := by unfold c; linarith [(phase_bounds ht').2]
  have hM : 0 < M := by have := odds_gt_one ht'; unfold M; positivity
  have hσ := sd_pos hp (by linarith)
  intro ε hε
  let r := sd z * Real.sqrt (ε/(8*M))
  have hσ' : 0 < sd z := hσ
  have hr : 0 < r := by unfold r; positivity
  have hn : 2*(r/sd z)^2*M = ε/4 := by
    rw [show r / sd z = Real.sqrt (ε/(8*M)) from mul_div_cancel_left₀ _ hσ'.ne',
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hlim := (b.value.const_sub (x (s+1))).div_const (c*r)
  rw [sub_self,zero_div] at hlim
  filter_upwards [hlim.eventually_lt_const (by positivity : 0 < ε/(4*M))] with n hn' i hi hwi
  obtain ⟨U,hU⟩ := penalized_exists (b.standard n) r
  have hnear : (b.T n).dist (s+1) (b.V n) U ≤ ε/(4*M) :=
    ((le_div_iff₀ (mul_pos hc hr)).mpr
      (by rw [mul_comm]; exact hU.near ht' ht (b.standard n))).trans hn'.le
  have h₁ := mixed_indices hs (b.standard n) hi (lt_of_lt_of_le hδ hwi)
  have hh := hU.row_bound ht' hr.le hi h₁
    (filter_subset (fun j => b.rawSlope n j < 0) ((b.V n).erase i)) (by
      intro j hj hup
      obtain ⟨hj',hj''⟩ := mem_filter.mp hj
      exact hj''.not_ge (hup.signed hs hu (b.standard n) (mem_of_mem_erase hj')).1)
  apply hh.trans
  rw [le_div_iff₀ (by positivity)] at hnear
  change 2*(M*_)+2*(r/sd z)^2*M ≤ ε
  linarith only [hnear,hn,hε]

end
end FixT
