module

public import FixT.ThreeGradient

/-! Two ways to expand the three-colour quadratic expression. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

variable {V S : Edge} {T : Table}

theorem bias_pos : 0 < p 3 := by norm_num [p]
theorem bias_lt : p 3 < 1 := by norm_num [p]

def row₀ (f : Edge → ℝ) : TF := fun A _ => f A
def row₁ (f : Edge → ℝ) : TF := fun _ D => f D
def row₂ (V : Edge) (f : Edge → ℝ) : TF := fun A D => f ((V \ A) \ D)

theorem row_same (V : Edge) (f g : Edge → ℝ) :
    ip V (row₀ f) (row₀ g) = ∑ S ∈ V.powerset, coeff (p 3) V f S * coeff (p 3) V g S :=
  (avg_marginal V (fun A => f A * g A)).trans (parseval bias_pos bias_lt V f g)

theorem disjoint_sum (V : Edge) (f g : Edge → ℝ) :
    pair (p 3) V f (disjointAvg (1/2) V g) =
      ∑ S ∈ V.powerset, corr #S * coeff (p 3) V f S * coeff (p 3) V g S := by
  have hz : (1/2)*(1-p 3) = p 3 := by norm_num [p]
  rw [show disjointAvg (1/2) V g = noise (p 3) (-(1/2)) V g from
    funext (disjoint_noise bias_pos bias_lt hz V g),noise_pair]
  simp only [corr,neg_div]

theorem row_different (V : Edge) (f g : Edge → ℝ) :
    ip V (row₀ f) (row₁ g) =
      ∑ S ∈ V.powerset, corr #S * coeff (p 3) V f S * coeff (p 3) V g S := by
  rw [← disjoint_sum]
  exact bern_congr fun A _ => bern_mul (1/2) (V \ A) (f A) g

theorem row_product (V : Edge) (f : Edge → ℝ) (g : TF) :
    ip V (row₀ f) g = ∑ S ∈ V.powerset, coeff (p 3) V f S * proj V g S := by
  unfold proj
  rw [← parseval bias_pos bias_lt]
  exact bern_congr fun A _ => bern_mul (1/2) (V \ A) (f A) (g A)

theorem row_external (V : Edge) (f : Edge → ℝ) (g : TF) :
    ip V (row₂ V f) g = ∑ S ∈ V.powerset, coeff (p 3) V f S * outer V g S := by
  let H := fun S => coeff (p 3) V f S • (g * direction S)
  have hh : ip V (row₂ V f) g = avg V (∑ S ∈ V.powerset, H S) := by
    apply avg_congr
    intro A _ D _
    change f ((V \ A) \ D) * g A D = _
    rw [← reconstruction bias_pos bias_lt V f ((sdiff_subset ..).trans (sdiff_subset ..)),sum_mul]
    have he : (∑ S ∈ V.powerset, H S) A D = ∑ S ∈ V.powerset, H S A D := by
      suffices h : ∀ I : Family, (∑ S ∈ I, H S) A D = ∑ S ∈ I, H S A D from h _
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | @insert x I hi ih => rw [sum_insert hi,sum_insert hi,Pi.add_apply,Pi.add_apply,ih]
    rw [he]
    refine sum_congr rfl fun S hs => ?_
    simp only [H,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,third_axis (mem_powerset.mp hs)]
    ring
  rw [hh,avg_sum]
  exact sum_congr rfl fun _ _ => avg_smul ..

def orthTerm (V : Edge) (T : Table) (S : Edge) :=
  (-4*cq V T S + 12*cp V T S) * (corr #S*cb V T S - cq V T S)

theorem orth_sum (hn : Below V T.K T.B) :
    ∑ S ∈ V.powerset, orthTerm V T S = 0 := by
  let F := fun A => -4 * cond V (indQ T) A + 12 * cond V (indP T) A
  have hh : pair (p 3) V F (disjointAvg (1/2) V (indB T)) -
      pair (p 3) V F (cond V (indQ T)) = 0 := by
    simp only [pair,← bern_sub,← mul_sub,F]
    exact conditional_orthogonal hn
  rw [disjoint_sum, parseval bias_pos bias_lt, ← sum_sub_distrib] at hh
  refine Eq.trans (sum_congr rfl fun S _ => ?_) hh
  simp only [orthTerm,cb,cq,cp,proj,F,coeff_add,coeff_mul]
  ring

def mainTerm (V : Edge) (T : Table) (S : Edge) :=
  let b := cb V T S
  let k := ck V T S
  termA b k b k + corr #S*termB b k b k + termC b k (cq V T S) (cp V T S) +
    termD b k (outer V (indQ T) S) (outer V (indP T) S)

def raw (V : Edge) (T : Table) : TF := fun A D =>
  let C := (V \ A) \ D
  integrand (indB T A) (indK T A) (indB T D) (indK T D)
    (indQ T A D) (indP T A D) (indQ T D C) (indP T D C)

theorem mean_raw (h : Standard 3 V T) : meanR (law V T) = avg V (raw V T) := by
  rw [(law_moments h.legal h.nested).2.2.2.2, avg_sum_rows]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨ha,hd⟩ := mem_partitions.mp hs
  have hd' := hd.trans (sdiff_subset ..)
  have hc : last V s ⊆ V := (sdiff_subset ..).trans (sdiff_subset ..)
  simp only [R,word,B,K,Q,P,pairQ,pairP,high_level,pos_level h.nested _ ha,
    pos_level h.nested _ hd',pos_level h.nested _ hc]
  rfl

theorem avg_last (V : Edge) (f : Edge → ℝ) (g : TF) :
    avg V (fun A D => f A * g D ((V \ A) \ D)) = ip V (row₂ V f) g := by
  rw [avg_swap,avg_flip]
  apply avg_congr
  intro A ha D hd
  have he : (V \ ((V \ A) \ D)) \ A = D := by
    have ha' : A ⊆ V := ha
    ext x
    simp only [mem_sdiff]
    have h : x ∈ D → x ∈ V ∧ x ∉ A := fun hx => mem_sdiff.mp (hd hx)
    grind
  simp only [he]
  rfl

def shifted (V : Edge) (g : TF) : TF := fun A D => g D ((V \ A) \ D)

theorem raw_expansion (V : Edge) (T : Table) :
    avg V (raw V T) = ∑ S ∈ V.powerset, mainTerm V T S +
      4*ip V (indQ T) (indQ T) + 4*ip V (indP T) (indP T) := by
  let b := indB T
  let k := indK T
  let q := indQ T
  let p := indP T
  have he : raw V T =
      (38:ℝ) • (row₀ b * row₀ b) + (37:ℝ) • (row₀ b * row₀ k) +
      (27:ℝ) • (row₀ k * row₀ k) + (25:ℝ) • (row₀ b * row₁ b) +
      (38:ℝ) • (row₀ b * row₁ k) + (17:ℝ) • (row₀ k * row₁ k) +
      (-8:ℝ) • (row₀ b * q) + (21:ℝ) • (row₀ k * q) +
      (-32:ℝ) • (row₀ b * p) + (-31:ℝ) • (row₀ k * p) +
      (6:ℝ) • (row₀ b * shifted V q) + (2:ℝ) • (row₀ k * shifted V q) +
      (12:ℝ) • (row₀ b * shifted V p) +
      (4:ℝ) • (q*q) + (4:ℝ) • (p*p) := by
    funext A D
    simp only [raw,integrand,termA,termB,termC,termD,Pi.add_apply,Pi.smul_apply,
      Pi.mul_apply,smul_eq_mul,row₀,row₁,shifted,b,k,p,q]
    ring
  have hk (f : Edge → ℝ) (g : TF) :
      ip V (row₀ f) (shifted V g) = ip V (row₂ V f) g := avg_last V f g
  rw [he]
  have fold_ip (f g : TF) : avg V (f*g) = ip V f g := rfl
  simp only [avg_add,avg_smul,fold_ip,hk,row_same,row_different,row_external]
  simp only [row_product]
  congr 1
  congr 1
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  unfold mainTerm termA termB termC termD cb ck cq cp b k q p
  ring

end
end FixT.Three
