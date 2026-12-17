module

public import FixT.CoarseMark

/-! Combine the two positive terms of the marked score in the large-s regime. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Table
noncomputable section
variable {s i : ℕ} {T : Table} {V : Edge}

def intact (T : Table) (i : ℕ) (A : Edge) := T.middleRow A ∧ T.middleRow (insert i A)
def joint (T : Table) (s : ℕ) (V : Edge) (i : ℕ) :=
  pair (p (s+1)) (V.erase i) (fun A => flag (T.K A)) (disjointAvg (p s) (V.erase i) (T.sameMid i))

theorem joint_bounds (hs : 3 ≤ s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    let κ := prob (s+1) V T.K + p s*T.beta (s+1) V i
    let l := prob (s+1) V T.middleRow - T.eta (s+1) V i - p s*T.beta (s+1) V i
    0 ≤ T.joint s V i ∧ κ*l-p s*(1+p s)*Real.sqrt κ/4 ≤ T.joint s V i := by
  obtain ⟨hz,hz',_,hg,hg'⟩ := conditional_bias hs
  have he : prob (s+1) (V.erase i) T.K = prob (s+1) V T.K + p s*T.beta (s+1) V i := by
    have hh := bern_congr (p := p (s+1)) (U := V.erase i) (fun A ha => hd.split_K ha)
    rw [bern_add,hd.keep_mean hs hi,falls_mean hs] at hh
    exact hh.trans (by ring)
  have he' : prob (s+1) (V.erase i) (T.intact i) = _ := hd.same_mean hs ht hi
  constructor
  · exact pair_nonneg hz.le hz'.le (fun _ _ => flag_nonneg _)
      (fun A _ => (bern_const ..).ge.trans (bern_le hg.le hg' fun _ _ => flag_nonneg _))
  have h := joint_indicator hs (V.erase i) T.K (T.intact i) fun _ _ hk hv => hv.1.2 hk
  dsimp only at h
  rw [he,he'] at h
  exact h

theorem marked_positive (hs : 8 ≤ s) (hd : T.Down V i) :
    let c := odds s
    let z := p (s+1)
    let Q := pair z (V.erase i)
    let D := disjointAvg (p s) (V.erase i)
    3/2*c*T.joint s V i ≤ (c+1)*Q (T.keep i) (D T.mid) +
      (c+1-2*z)*Q (T.falls i) (D (T.sameMid i)) := by
  have hs' : 3 ≤ s := by omega
  obtain ⟨hz,hz',_,hg,hg'⟩ := conditional_bias hs'
  have hC := odds_pos hs'
  have hC' := (odds_wide hs).2.2.2.2
  dsimp only
  unfold joint pair
  rw [← bern_mul,← bern_mul,← bern_mul,← bern_add]
  apply bern_le hz.le hz'.le
  intro A ha
  let W := V.erase i
  let d := disjointAvg (p s) W (T.sameMid i) A
  have hp : 0 ≤ d := (bern_const ..).ge.trans (bern_le hg.le hg' fun _ _ => flag_nonneg _)
  have hh : d ≤ disjointAvg (p s) W T.mid A :=
    bern_le hg.le hg' fun _ _ => flag_mono And.left
  have h₁ : 0 ≤ T.keep i A := flag_nonneg _
  have h₂ : 0 ≤ T.falls i A := flag_nonneg _
  dsimp only
  rw [hd.split_K ha]
  change 3/2*odds s*((_+_)*d) ≤ (odds s+1)*(T.keep i A * disjointAvg (p s) W T.mid A) +
    (odds s+1-2*p (s+1))*(T.falls i A*d)
  rw [add_mul,mul_add]
  apply add_le_add
  · exact mul_le_mul (by linarith : 3/2*odds s ≤ odds s+1)
      (mul_le_mul_of_nonneg_left hh h₁) (mul_nonneg h₁ hp) (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h₂ hp)

theorem negative_loss (hs : 3 ≤ s) (ht : Standard (s+1) V T) (hi : i ∈ V) :
    let c := odds s
    let z := p (s+1)
    let g := p s
    let η := T.eta (s+1) V i
    let m := T.downSize s V i
    c*(1-2*z)*pair z (V.erase i) (T.dies i) (disjointAvg g (V.erase i) (T.loss c i)) ≤
      (1-g^2)*m*((1-g^2)*c*η+chiMax s) := by
  obtain ⟨hp,hp',_,hg,hg'⟩ := conditional_bias hs
  have hc := odds_pos hs
  obtain ⟨hb,hη⟩ := T.section_probs hs V i
  let g := p s
  let c := odds s
  let β := T.beta (s+1) V i
  let η := T.eta (s+1) V i
  let m := T.downSize s V i
  have hd : 0 ≤ 1-g^2 := sub_nonneg.mpr (pow_le_one₀ hg.le hg')
  have hχ : p (s+1)*g*c^2*η + g/4*β*(1-(1+g)*β) ≤ m*chiMax s := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (p (s+1)*g*c) (g/4))
      (mul_nonneg hc.le hη.1)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right (p (s+1)*g*c) (g/4)) hb.1
    dsimp only [m,downSize,chiMax,β,η,c,g] at *
    linarith only [h₁,h₂,show 0 ≤ p s*(1+p s)*(T.beta (s+1) V i)^2 by positivity]
  have he : 1-2*p (s+1) = (1-g^2)*q (s+1)^2 := by
    have hq := (probs (show 3 ≤ s+1 by omega)).2.2
    rw [sub_mul,one_mul,← mul_pow,show g*q (s+1) = p (s+1) from p_relation hs]
    rw [show q (s+1) = 1-p (s+1) by linarith]; ring
  have h := jump_bound hs ht.extend hi
  dsimp only at h ⊢
  rw [he]
  unfold dies
  unfold m downSize β η g c at hχ
  unfold g at *
  unfold downSize
  linarith only [mul_le_mul_of_nonneg_left h hd,mul_le_mul_of_nonneg_left hχ hd]

end
end FixT.Table
