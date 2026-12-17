module

public import FixT.HeavyDomain

/-! A marked coordinate exposes residual Fourier energy by conditioning
on all the remaining bits. -/

@[expose] public section
open Finset Filter Topology LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Heavy
noncomputable section
variable {s i : ℕ} {T : Table} {V : Edge} {b : Chain s}

theorem conditional_variance {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hi : i ∈ V) (f : Edge → ℝ) :
    z*(1-z)*pair z (V.erase i) (diff i f) (diff i f) ≤ pair z V f f := by
  unfold pair
  conv_rhs => arg 2; rw [← insert_erase hi]
  rw [bern_insert (notMem_erase i V)]
  rw [← bern_mul]
  apply bern_le hz hz'
  intro A _
  unfold diff
  linarith only [sq_nonneg ((1-z)*f A + z*f (insert i A))]

theorem variance_cost (hs : 3 ≤ s) (ht : Standard (s+1) V T)
    (hi : i ∈ V) (hd : T.Down V i) :
    let C := odds s
    let β := T.beta (s+1) V i
    let η := T.eta (s+1) V i
    p s*(q (s+1)*(β+C^2*η) - T.downSize s V i ^ 2) ≤ T.secondMoment s V - T.linearEnergy s V := by
  let g := p s
  let q₀ := q (s+1)
  let z := p (s+1)
  let C := odds s
  let W := V.erase i
  let M := T.downSize s V i
  let R := fun A => T.J s A - T.Y s V A
  let N := T.loss C i
  let A := T.beta (s+1) V i + C^2*T.eta (s+1) V i
  obtain ⟨hz,hz',he,hg,_⟩ := conditional_bias hs
  have h₁ : pair z V R R = T.secondMoment s V - T.linearEnergy s V := by
    have hh : pair z V (T.Y s V) (T.J s) = T.linearEnergy s V :=
      first_inner hz hz' V (T.J s)
    have hy : pair z V (T.Y s V) (T.Y s V) = T.linearEnergy s V := rfl
    have heq : pair z V R R = T.secondMoment s V -
        2*pair z V (T.Y s V) (T.J s) + pair z V (T.Y s V) (T.Y s V) := by
      unfold Table.secondMoment pair
      rw [← bern_mul,← bern_sub,← bern_add]
      exact bern_congr fun _ _ => by unfold R; ring
    rw [heq,hh,hy];ring
  have hid : pair z W (diff i R) (diff i R) =
      bern z W (fun X => T.falls i X+C^2*T.dies i X) -
      2*((1+g)*M)*bern z W N + ((1+g)*M)^2 := by
    rw [pair,← bern_mul,← bern_sub]
    conv_rhs => rhs; rw [← bern_const z W (((1+g)*M)^2)]
    rw [← bern_add]
    apply bern_congr
    intro X hx
    have hJ : T.J s (insert i X)-T.J s X = -N X := hd.tilt_diff (hx.trans (erase_subset ..)) C
    have hY : T.Y s V (insert i X) = T.Y s V X-(1+g)*M := hd.linear_step hs hi hx
    have hN : N X ^ 2 = T.falls i X+C^2*T.dies i X := by
      have hh := ht.extend _ (hx.trans (erase_subset ..)) i hi
      by_cases hk : T.dropHigh i X
      · have hf : ¬ T.dropLow i X := fun h => h.2 (hh hk.1)
        simp [N,Table.loss,Table.dies,Table.falls,flag,hk,hf]
      by_cases hl : T.dropLow i X <;> simp [N,Table.loss,Table.dies,Table.falls,flag,hk,hl]
    have he₀ : diff i R X = -N X+(1+g)*M := by unfold diff R;linarith only [hJ,hY]
    rw [he₀,← hN]
    ring
  have hN (d : ℝ) : bern z W (fun X => T.falls i X+d*T.dies i X) =
      (1+g)*(T.beta (s+1) V i+d*T.eta (s+1) V i) := by
    rw [bern_add,bern_mul,Table.falls_mean hs,Table.dies_mean hs]
    unfold g;ring
  have hn : bern z W N = (1+g)*M := hN C
  rw [hN,hn] at hid
  have hv := conditional_variance hz.le hz'.le hi R
  have hq : 1-z = q₀ := by unfold z q₀; linarith [(probs (by omega : 3 ≤ s+1)).2.2]
  change z*(1-z)*pair z W (diff i R) (diff i R) ≤ pair z V R R at hv
  rw [h₁,hq,hid,← show g*q₀ = z from p_relation hs] at hv
  have hq' : (1+g)*q₀ = 1 := bias_inverse hs
  change g*(q₀*A - M^2) ≤ _
  unfold A
  linarith only [hv,congrArg (fun x => g*q₀*(T.beta (s+1) V i+C^2*T.eta (s+1) V i)*x) hq',
    congrArg (fun x => g*M^2*x^2) hq']

theorem limit_cost (hs : 3 ≤ s) (k : b.Peak) :
    p s*(q (s+1)*(k.β+odds s^2*k.η)-b.m^2) ≤ secondParam s*b.ell-b.v := by
  have ht := (((k.high.add (k.low.const_mul (odds s^2))).const_mul (q (s+1))).sub
    ((b.peak_limit hs).1.pow 2)).const_mul (p s)
  apply le_of_tendsto_of_tendsto ht (b.second_limit.sub (b.v_limit hs))
  filter_upwards [k.marked] with n hi
  rw [hi.2.2]
  exact variance_cost hs (b.standard n) hi.1 hi.2.1

end
end FixT.Heavy
