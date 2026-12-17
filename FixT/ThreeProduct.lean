module

public import FixT.ThreeColoring
public import FixT.ThreeSupport

/-! Product averages of functions of two disjoint colour classes. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge

namespace FixT.Three

noncomputable section

abbrev TF := Edge → Edge → ℝ
abbrev Local := Fin 3 → ℝ

def avg (V : Edge) (f : TF) := bern (p 3) V fun A => bern (1/2) (V \ A) (f A)
def ip (V : Edge) (f g : TF) := avg V (f*g)

variable {V S U : Edge} {i : ℕ} {f g : TF}

theorem avg_congr (h : ∀ A ⊆ V, ∀ D ⊆ V \ A, f A D = g A D) :
    avg V f = avg V g :=
  bern_congr fun A ha => bern_congr (h A ha)

theorem avg_nonneg (h : ∀ A ⊆ V, ∀ D ⊆ V \ A, 0 ≤ f A D) : 0 ≤ avg V f := by
  have hp := probs (show 3 ≤ 3 by decide)
  exact (bern_const (p 3) V 0).ge.trans (bern_le hp.1.le (by linarith [hp.2.1,hp.2.2])
    (fun A ha => (bern_const (1/2) (V \ A) 0).ge.trans
      (bern_le (by norm_num) (by norm_num) (h A ha))))

theorem avg_const (V : Edge) (x : ℝ) : avg V (fun _ _ => x) = x := by
  simp only [avg, bern_const]

theorem avg_add (V : Edge) (f g : TF) : avg V (f+g) = avg V f + avg V g := by
  change avg V (fun A D => f A D + g A D) = _
  simp only [avg, bern_add]

theorem avg_smul (V : Edge) (x : ℝ) (f : TF) : avg V (x • f) = x * avg V f := by
  change avg V (fun A D => x*f A D) = _
  simp only [avg, bern_mul]

theorem avg_sum {ι : Type*} (V : Edge) (I : Finset ι) (f : ι → TF) :
    avg V (∑ i ∈ I, f i) = ∑ i ∈ I, avg V (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact avg_const _ 0
  | @insert i I hi ih => rw [sum_insert hi, sum_insert hi, avg_add, ih]

theorem ip_comm (V : Edge) (f g : TF) : ip V f g = ip V g f := by rw [ip,ip,mul_comm]
theorem ip_add (V : Edge) (f g h : TF) : ip V (f+g) h = ip V f h + ip V g h := by
  rw [ip,add_mul,avg_add]; rfl
theorem ip_add' (V : Edge) (f g h : TF) : ip V f (g+h) = ip V f g + ip V f h := by
  rw [ip,mul_add,avg_add]; rfl
theorem ip_smul (V : Edge) (x : ℝ) (f g : TF) : ip V (x • f) g = x * ip V f g := by
  rw [ip,smul_mul_assoc,avg_smul]; rfl
theorem ip_smul' (V : Edge) (x : ℝ) (f g : TF) : ip V f (x • g) = x * ip V f g := by
  rw [ip,mul_smul_comm,avg_smul]; rfl
theorem ip_sum {ι : Type*} (V : Edge) (I : Finset ι) (f : ι → TF) (g : TF) :
    ip V (∑ i ∈ I, f i) g = ∑ i ∈ I, ip V (f i) g := by rw [ip,sum_mul,avg_sum]; rfl
theorem ip_sum' {ι : Type*} (V : Edge) (I : Finset ι) (f : ι → TF) (g : TF) :
    ip V g (∑ i ∈ I, f i) = ∑ i ∈ I, ip V g (f i) := by rw [ip,mul_sum,avg_sum]; rfl

theorem avg_insert (hi : i ∉ V) (f : TF) :
    avg (insert i V) f = avg V fun A D =>
      (f (insert i A) D + f A (insert i D) + f A D)/3 := by
  rw [avg, bern_insert hi]
  apply bern_congr
  intro A ha
  have h₁ : insert i V \ A = insert i (V \ A) := by
    have hiA := notMem_mono ha hi
    ext j
    simp only [mem_sdiff,mem_insert]
    grind
  have h₂ : insert i V \ insert i A = V \ A := by
    ext j
    simp only [mem_sdiff,mem_insert]
    grind
  rw [h₁,h₂,bern_insert (notMem_mono (sdiff_subset ..) hi), ← bern_mul, ← bern_mul,
    ← bern_add]
  apply bern_congr
  intro D _
  rw [show p 3 = 1/3 by norm_num [p]]
  ring

def colour (A D : Edge) (i : ℕ) : Fin 3 := if i ∈ A then 0 else if i ∈ D then 1 else 2

def tensor (S : Edge) (a : ℕ → Local) : TF :=
  fun A D => ∏ i ∈ S, a i (colour A D i)

def localMean (a : Local) := (a 0 + a 1 + a 2)/3
def dot (a b : Local) := localMean (a*b)

theorem tensor_ignore (hi : i ∉ S) (a : ℕ → Local) (A D : Edge) :
    tensor S a (insert i A) D = tensor S a A D ∧ tensor S a A (insert i D) = tensor S a A D := by
  constructor <;> refine prod_congr rfl fun j hj => ?_ <;>
    simp [colour,ne_of_mem_of_not_mem hj hi]

theorem avg_tensor (hs : S ⊆ V) (a : ℕ → Local) :
    avg V (tensor S a) = ∏ i ∈ S, localMean (a i) := by
  induction V using Finset.induction_on generalizing S with
  | empty =>
    have : S = ∅ := subset_empty.mp hs
    subst S
    rw [show tensor ∅ a = fun _ _ => 1 by funext A D; simp [tensor], avg_const, prod_empty]
  | @insert i V hi ih =>
    rw [avg_insert hi]
    by_cases his : i ∈ S
    · let R := S.erase i
      have hir : i ∉ R := notMem_erase _ _
      have hr : R ⊆ V := by
        intro j hj
        exact (mem_insert.mp (hs (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
      rw [← insert_erase his, prod_insert hir, ← ih hr, ← avg_smul]
      apply avg_congr
      intro A ha D hd
      have hiA := notMem_mono ha hi
      have hiD := notMem_mono (hd.trans (sdiff_subset ..)) hi
      have he (X Y : Edge) : tensor (insert i R) a X Y =
          a i (colour X Y i) * tensor R a X Y := prod_insert hir
      have ht := tensor_ignore hir a A D
      change (tensor (insert i R) a (insert i A) D + tensor (insert i R) a A (insert i D) +
        tensor (insert i R) a A D)/3 = localMean (a i) * tensor R a A D
      rw [he,he,he,ht.1,ht.2]
      simp [colour,hiA,hiD,localMean]
      ring
    · have hr : S ⊆ V := fun j hj => (mem_insert.mp (hs hj)).resolve_left
        (ne_of_mem_of_not_mem hj his)
      rw [← ih hr]
      apply avg_congr
      intro A _ D _
      rw [(tensor_ignore his a A D).1,(tensor_ignore his a A D).2]
      ring

theorem ip_tensor (hs : S ⊆ V) (a b : ℕ → Local) :
    ip V (tensor S a) (tensor S b) = ∏ i ∈ S, dot (a i) (b i) := by
  have he : tensor S a * tensor S b = tensor S (a*b) := by
    funext A D
    simp [tensor,prod_mul_distrib]
  rw [ip, he, avg_tensor hs]
  rfl

/-- A component supported exactly on S. This criterion is stable under finite
linear combinations and gives orthogonality without choosing a tensor basis. -/
structure Mode (S : Edge) (f : TF) : Prop where
  inside : ∀ i ∈ S, ∀ A D : Edge, i ∉ A → i ∉ D →
    f (insert i A) D + f A (insert i D) + f A D = 0
  outside : ∀ i ∉ S, ∀ A D : Edge,
    f (insert i A) D = f A D ∧ f A (insert i D) = f A D

theorem Mode.add (hf : Mode S f) (hg : Mode S g) : Mode S (f+g) := by
  constructor
  · intro i hi A D ha hd
    simp only [Pi.add_apply]
    linarith only [hf.inside i hi A D ha hd,hg.inside i hi A D ha hd]
  · intro i hi A D
    simp only [Pi.add_apply, (hf.outside i hi A D).1, (hg.outside i hi A D).1,
      (hf.outside i hi A D).2, (hg.outside i hi A D).2, and_self]

theorem Mode.smul (hf : Mode S f) (x : ℝ) : Mode S (x • f) := by
  constructor
  · intro i hi A D ha hd
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hf.inside i hi A D ha hd, mul_zero]
  · intro i hi A D
    simp only [Pi.smul_apply, (hf.outside i hi A D).1, (hf.outside i hi A D).2, and_self]

theorem Mode.sum {ι : Type*} {I : Finset ι} {F : ι → TF} (h : ∀ i ∈ I, Mode S (F i)) :
    Mode S (∑ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨by simp,by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem tensor_mode (S : Edge) (a : ℕ → Local) (ha : ∀ i ∈ S, localMean (a i) = 0) :
    Mode S (tensor S a) := by
  refine ⟨?_, fun _ hi => tensor_ignore hi a⟩
  intro i hi A D hA hD
  have hh := ha i hi
  rw [localMean, div_eq_zero_iff] at hh
  have ht := tensor_ignore (notMem_erase i S) a A D
  have he (X Y : Edge) : tensor S a X Y =
      a i (colour X Y i) * tensor (S.erase i) a X Y :=
    (mul_prod_erase _ _ hi).symm
  rw [he,he,he,ht.1,ht.2,← add_mul,← add_mul]
  simp only [colour,hA,hD,mem_insert_self,ite_true,ite_false,
    hh.resolve_right (by norm_num),zero_mul]

private theorem ip_orth_one (hf : Mode S f) (hg : Mode U g) (hs : S ⊆ V)
    (hi : i ∈ S) (hi' : i ∉ U) : ip V f g = 0 := by
  rw [ip, ← insert_erase (hs hi), avg_insert (notMem_erase _ _)]
  refine Eq.trans ?_ (avg_const (V.erase i) 0)
  apply avg_congr
  intro A ha D hd
  have h₁ := hf.inside i hi A D (notMem_mono ha (notMem_erase _ _))
    (notMem_mono (hd.trans (sdiff_subset ..)) (notMem_erase _ _))
  have h₂ := hg.outside i hi' A D
  simp only [Pi.mul_apply, h₂.1, h₂.2, ← add_mul, h₁, zero_mul, zero_div]

theorem Mode.orthogonal (hf : Mode S f) (hg : Mode U g) (hs : S ⊆ V) (hu : U ⊆ V)
    (hne : S ≠ U) : ip V f g = 0 := by
  by_cases h : S ⊆ U
  · obtain ⟨i,hi,hi'⟩ := not_subset.mp (fun hu' => hne (Subset.antisymm h hu'))
    rw [ip_comm]
    exact ip_orth_one hg hf hu hi hi'
  obtain ⟨i,hi,hi'⟩ := not_subset.mp h
  exact ip_orth_one hf hg hs hi hi'

end
end FixT.Three
