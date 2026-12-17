module

public import FixT.LightLocal

/-! At the endpoint a = 1/10 center at the limiting mean. The discrepancy
of the finite mean contributes an explicit squared error. -/

@[expose] public section
open Finset LargeKT LargeKT.Bridge FixT.Cube Filter Topology
namespace FixT.Light
noncomputable section
variable {s : ℕ} {T : Table} {V : Edge} {a : ℝ}

def biasError (s : ℕ) (a u : ℝ) := (1+Cube.midpoint (p s))*(u-a)
def costBound (s : ℕ) (a u : ℝ) :=
  let e := biasError s a u
  let R := width (p s)^2*(u-u^2)+e^2
  (input s).J*((Real.sqrt R-e)/(10*a))+(input s).D*(R/(10*a)^2)

theorem short_point (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T)
    (ha : 1/10 ≤ a) {X : Edge} (hx : X ⊆ V) :
    let R := remainder (p (s+1)) (p s) V T.mid X + biasError s a (prob (s+1) V T.middleRow)
    (20*a)*T.missing s V X ≤ |R|-R ∧ (10*a)^2*T.missing s V X^2 ≤ R^2 := by
  let R := remainder (p (s+1)) (p s) V T.mid X + biasError s a (prob (s+1) V T.middleRow)
  have he : 10*a*T.missing s V X ≤ max 0 (-R) := by
    unfold Table.missing
    by_cases hk : T.K X
    · have hm : T.mid X = 0 := flag_not _ (fun h => h.2 hk)
      have hz := z_nonneg hs hu ht.legal ht.nested hx (ht.nested X hx hk)
      have hZ := Table.Z_middle hs hu ht hx hk
      have hR : R = disjointAvg (p s) V T.mid X-(1+Cube.midpoint (p s))*a := by
        unfold R remainder biasError
        rw [hm,show prob (s+1) V T.middleRow = bern (p (s+1)) V T.mid from rfl]
        ring
      rw [flag_of _ hk,one_mul,hR]
      rcases le_total ((1+Cube.midpoint (p s))/10) (T.Z s V X) with he|he
      · rw [max_eq_left (sub_nonpos.mpr he),mul_zero]; exact le_max_left ..
      rw [max_eq_right (sub_nonneg.mpr he)]
      exact le_max_of_le_right (by linarith only [hZ,mul_nonneg (by linarith : 0 ≤ 10*a-1) hz])
    rw [flag_not _ hk,zero_mul,mul_zero]; exact le_max_left ..
  change (20*a)*T.missing s V X ≤ |R|-R ∧ (10*a)^2*T.missing s V X^2 ≤ R^2
  constructor
  · rcases le_total R 0 with h|h
    · rw [max_eq_right (by linarith)] at he; rw [abs_of_nonpos h]; linarith
    rw [max_eq_left (by linarith)] at he; rw [abs_of_nonneg h]; linarith
  rw [← mul_pow,← sq_abs R]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith)
    (mul_nonneg (flag_nonneg _) (le_max_left ..))) (he.trans (max_le (abs_nonneg _) (neg_le_abs _))) _

theorem extra_point (hs : 3 ≤ s) (T : Table) (V : Edge) (X : Edge) :
    let W := input s
    W.params.extra T s V X ≤ W.J*(2*T.missing s V X)+W.D*T.missing s V X^2 := by
  let W := input s
  have h := good hs
  have hj : 0 < W.J := h.geom.2.2.2.2.2.1
  change W.params.extra T s V X ≤ W.J*(2*T.missing s V X)+W.D*T.missing s V X^2
  rw [Quartic.Params.extra,Quartic.Params.penalty,W.J_eq h.l_pos,max_eq_right hj.le]
  by_cases hk : T.K X
  · rw [Table.missing,flag_of _ hk,one_mul,one_mul]
    change 2*W.J*max 0 (W.Z-T.Z s V X) + _ ≤ W.J*(2*max 0 (W.Z-T.Z s V X)) + W.D*(max 0 (W.Z-T.Z s V X))^2
    rw [mul_comm (2:ℝ),mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.shortfall (sq_nonneg _))
  simp [Table.missing,flag,hk]

theorem cost_bound (hs : 3 ≤ s) (hu : Upper s) (ht : Standard (s+1) V T) (ha : 1/10 ≤ a) :
    bern (p (s+1)) V ((input s).params.extra T s V) ≤
      costBound s a (prob (s+1) V T.middleRow) := by
  let z := p (s+1)
  let g := p s
  let D := T.missing s V
  let u := prob (s+1) V T.middleRow
  let e := biasError s a u
  let F := remainder z g V T.mid
  let R := fun X => F X+e
  let W := input s
  obtain ⟨hz,hz',he,hg,hg'⟩ := conditional_bias hs
  have hF : bern z V F = 0 := remainder_mean hz hz' he ..
  have hR : bern z V R = e := by unfold R; rw [bern_add,hF,bern_const,zero_add]
  have hM : variance z V T.mid = u-u^2 := by
    rw [variance,show pair z V T.mid T.mid = u from indicator_sq (P := T.middleRow) (s+1) V]
    rfl
  have h₂ : pair z V R R ≤ width g^2*(u-u^2)+e^2 := by
    have heq : pair z V R R = pair z V F F + e^2 := by
      have hx : (fun X => R X*R X) = fun X => F X*F X+(2*e)*F X+e^2 := by
        funext X;unfold R;ring
      rw [pair,hx,bern_add,bern_add,bern_mul,hF,bern_const,mul_zero,add_zero]; rfl
    rw [heq,← hM]
    exact add_le_add (remainder_sq hz hz' he hg.le hg' ..) le_rfl
  have h₁ : bern z V (fun X => (20*a)*D X) ≤ bern z V (fun X => |R X|-R X) :=
    bern_le hz.le hz'.le fun _ hx => (short_point hs hu ht ha hx).1
  have h₃ : bern z V (fun X => (10*a)^2*D X^2) ≤ pair z V R R :=
    bern_le hz.le hz'.le fun X hx => by rw [← sq]; exact (short_point hs hu ht ha hx).2
  rw [bern_mul,bern_sub,hR] at h₁
  rw [bern_mul] at h₃
  have hr := (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt ((bern_abs_sq hz hz' V R).trans h₂))
  have hh := (le_abs_self _).trans hr
  have hp : 0 < a := by linarith
  have h₄ : 2*bern z V D ≤ (Real.sqrt (width g^2*(u-u^2)+e^2)-e)/(10*a) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [h₁,hh]
  have h₅ : bern z V (fun X => D X^2) ≤ (width g^2*(u-u^2)+e^2)/(10*a)^2 :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact h₃.trans h₂)
  have hv := good hs
  have hJ : 0 < W.J := hv.geom.2.2.2.2.2.1
  have hD : 0 < W.D := by unfold Data.D; have : W.g ≤ 1/3 := hv.g_le; linarith
  have ha' := bern_le hz.le hz'.le (U := V) (fun X _ => extra_point hs T V X)
  rw [bern_add,bern_mul,bern_mul,bern_mul] at ha'
  exact ha'.trans (add_le_add (mul_le_mul_of_nonneg_left h₄ hJ.le)
    (mul_le_mul_of_nonneg_left h₅ hD.le))

def expense (s : ℕ) (a : ℝ) :=
  let W := input s
  (W.J*W.g*W.Q/6+W.D*(W.g*W.Q)^2/(400*a))*(1-a)

theorem cost_limit (hs : 3 ≤ s) (hu : Upper s) {b : Chain s} (ha : 1/10 ≤ b.a) :
    AtMost (fun n => bern (p (s+1)) (b.V n) ((input s).params.extra (b.T n) s (b.V n)))
      (expense s b.a) := by
  let g := p s
  let W := input s
  have h₀ := good hs
  have hJ : 0 < W.J := h₀.geom.2.2.2.2.2.1
  have hp : 0 < b.a := by linarith
  have hl : b.a ≤ 8/10 := by have := b.uniform_mass hs hu;unfold Chain.ell at *;linarith
  have hβ : 9/100 ≤ b.a*(1-b.a) := by nlinarith
  have hg : 0 < g := (probs hs).1
  have hw : 0 < width g := by unfold width; positivity
  have hh : Real.sqrt (width g^2*(b.a-b.a^2))/(10*b.a) ≤ g*(1+g)/6*(1-b.a) := by
    rw [div_le_iff₀ (by positivity),Real.sqrt_le_iff]
    have : 0 < 1-b.a := sub_pos.mpr b.mass
    refine ⟨by positivity,?_⟩
    have hx := mul_nonneg (sq_nonneg (width g)) (mul_nonneg (show 0 ≤ b.a*(1-b.a) by linarith)
      (sub_nonneg.mpr hβ))
    unfold width at hx ⊢
    linarith only [hx]
  have hm := b.middle_limit
  have he := (hm.sub_const b.a).const_mul (1+Cube.midpoint g)
  have hr := ((hm.sub (hm.pow 2)).const_mul (width g^2)).add (he.pow 2)
  have hc := (((hr.sqrt.sub he).div_const (10*b.a)).const_mul W.J).add
    ((hr.div_const ((10*b.a)^2)).const_mul W.D)
  simp only [sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero] at hc
  refine atMost_of_limit hc ?_ (Eventually.of_forall fun n => cost_bound hs hu (b.standard n) ha)
  have hd : (width g^2*(b.a-b.a^2))/(10*b.a)^2 =
      (g*(1+g))^2/(400*b.a)*(1-b.a) := by unfold width;field_simp;ring
  rw [hd]
  change _ ≤ (W.J*g*(1+g)/6+W.D*(g*(1+g))^2/(400*b.a))*(1-b.a)
  simp only [div_eq_mul_inv] at *
  linarith only [mul_le_mul_of_nonneg_left hh hJ.le]

end
end FixT.Light
