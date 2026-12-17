module

public import FixT.ThreeGram

/-! Conditional colour projections and the contribution of a marked coordinate. -/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

variable {V S : Edge} {f : TF} {i : ℕ}

def Sym (f : TF) := ∀ A D, f A D = f D A
def cond (V : Edge) (f : TF) (A : Edge) := bern (1/2) (V \ A) (f A)
def proj (V : Edge) (f : TF) := coeff (p 3) V (cond V f)
def outer (V : Edge) (f : TF) (S : Edge) := ip V f (direction S)
def tag (V : Edge) (f : TF) (S : Edge) := ip V f (marked S)
def markDiff (i : ℕ) (f : TF) : TF := fun A D => f (insert i A) D - f A D

theorem avg_sum_rows (V : Edge) (f : TF) :
    avg V f = ∑ s ∈ partitions V, atom V s * f s.1 s.2 :=
  (conditional V (fun s => f s.1 s.2)).symm

theorem avg_swap (V : Edge) (f : TF) : avg V f = avg V (fun A D => f D A) := by
  rw [avg_sum_rows,avg_sum_rows]
  exact sum_bij' (fun s _ => swap₁ s) (fun s _ => swap₁ s)
    (fun _ hs => mem_swap₁ hs) (fun _ hs => mem_swap₁ hs)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem avg_flip (V : Edge) (f : TF) :
    avg V f = avg V (fun A D => f A ((V \ A) \ D)) := by
  rw [avg_sum_rows,avg_sum_rows]
  have hinv (s : Rows) (hs : s ∈ partitions V) : swap₂ V (swap₂ V s) = s := by
    change (⟨s.1, last V (swap₂ V s)⟩ : Rows) = _
    rw [last_swap₂ hs]
  refine sum_bij' (fun s _ => swap₂ V s) (fun s _ => swap₂ V s)
    (fun _ hs => mem_swap₂ hs) (fun _ hs => mem_swap₂ hs) hinv hinv ?_
  intro s hs
  change atom V s * f s.1 s.2 = atom V s * f s.1 (last V (swap₂ V s))
  rw [last_swap₂ hs]

theorem avg_marginal (V : Edge) (g : Edge → ℝ) :
    avg V (fun A _ => g A) = bern (p 3) V g := by simp only [avg,bern_const]

theorem first_axis (S A D : Edge) : pureTensor S (axis 0) A D = chi (p 3) S A := by
  refine prod_congr rfl fun i _ => ?_
  unfold axis colour bit
  split_ifs <;> norm_num at *

theorem third_axis (hs : S ⊆ V) (A D : Edge) :
    direction S A D = chi (p 3) S ((V \ A) \ D) := by
  refine prod_congr rfl fun i hi => ?_
  by_cases ha : i ∈ A <;> by_cases hd : i ∈ D <;> simp [bit,axis,colour,ha,hd,hs hi]

theorem projection (V S : Edge) (f : TF) :
    ip V f (pureTensor S (axis 0)) = proj V f S := by
  rw [ip,avg,proj,coeff]
  apply bern_congr
  intro A _
  rw [mul_comm (cond V f A),cond,← bern_mul]
  apply bern_congr
  intro D _
  simp only [Pi.mul_apply,first_axis,mul_comm]

theorem proj_empty (V : Edge) (f : TF) : proj V f ∅ = avg V f := by
  rw [proj,coeff_empty]
  rfl

theorem outer_empty (V : Edge) (f : TF) : outer V f ∅ = avg V f := by
  have h : direction ∅ = 1 := by funext A D; simp [direction,pureTensor,tensor]
  rw [outer,ip,h,mul_one]

def flip (c : Fin 3) := Equiv.swap (0 : Fin 3) 1 c

theorem colour_flip {A D : Edge} (h : Disjoint A D) (i : ℕ) :
    colour D A i = flip (colour A D i) := by
  by_cases ha : i ∈ A
  · simp [colour,ha,disjoint_left.mp h ha,flip]
  · by_cases hd : i ∈ D
    · simp [colour,ha,hd,flip]
    · simp [colour,ha,hd,flip,Equiv.swap_apply_def]

theorem Sym.tensor_flip (hf : Sym f) (V S : Edge) (a : ℕ → Local) :
    ip V f (tensor S a) = ip V f (tensor S fun i c => a i (flip c)) := by
  rw [ip,ip,avg_swap]
  apply avg_congr
  intro A _ D hd
  have h : Disjoint A D := disjoint_right.mpr fun _ hx => (mem_sdiff.mp (hd hx)).2
  simp only [Pi.mul_apply,tensor,colour_flip h,hf D A]

theorem axis_flip (c : Fin 3) : axis 0 (flip c) = axis 1 c ∧ axis 2 (flip c) = axis 2 c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [axis,flip,Equiv.swap_apply_def]

theorem Sym.shared (hf : Sym f) (V S : Edge) :
    ip V f (Three.shared S) = proj V f S := by
  have he := hf.tensor_flip V S (fun _ => axis 0)
  simp only [(axis_flip _).1] at he
  change ip V f (pureTensor S (axis 0)) = ip V f (pureTensor S (axis 1)) at he
  rw [Three.shared,ip_smul',ip_add',← he,projection]
  ring

theorem Sym.marked (hf : Sym f) (V S : Edge) :
    tag V f S = ip V f (bend S (axis 0) (tangent 1)) := by
  have he (i : ℕ) : ip V f (mark S (axis 0) (tangent 1) i) =
      ip V f (mark S (axis 1) (tangent 0) i) := by
    unfold mark
    rw [hf.tensor_flip]
    congr 2
    funext j c
    have h : axis 1 (flip c) = axis 0 c := by
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
        norm_num [axis,flip,Equiv.swap_apply_def]
    split <;> simp [tangent,h,(axis_flip c).1,(axis_flip c).2]
  rw [tag,Three.marked,ip_smul',ip_add']
  simp only [bend,ip_smul',ip_sum',he]
  ring

theorem axis_tangent :
    axis 0 0 + tangent 1 0 = 3*sd (p 3) ∧
    axis 0 1 + tangent 1 1 = 0 ∧ axis 0 2 + tangent 1 2 = -3*sd (p 3) := by
  have hp : 0 < p 3 := by norm_num [p]
  have hq : p 3 < 1 := by norm_num [p]
  have hs := sd_pos hp hq
  have hsq := sd_sq hp hq
  rw [show p 3 = 1/3 by norm_num [p]] at hs hsq
  norm_num [axis,tangent,p]
  constructor
  · field_simp; linarith
  constructor <;> field_simp <;> linarith

theorem mark_projection (hi : i ∈ S) (hs : S ⊆ V) (f : TF) :
    proj V f S + ip V f (mark S (axis 0) (tangent 1) i) =
      sd (p 3) * proj (V.erase i) (markDiff i f) (S.erase i) := by
  rw [← projection, ← projection, ← ip_add',ip,ip,← avg_smul]
  conv_lhs => rw [← insert_erase (hs hi),avg_insert (notMem_erase _ _)]
  refine avg_congr ?_
  intro A ha D hd
  have hiA := notMem_mono ha (notMem_erase _ _)
  have hiD := notMem_mono (hd.trans (sdiff_subset ..)) (notMem_erase _ _)
  have he (X Y : Edge) :
      (pureTensor S (axis 0) + mark S (axis 0) (tangent 1) i) X Y =
      (axis 0 (colour X Y i) + tangent 1 (colour X Y i)) *
        pureTensor (S.erase i) (axis 0) X Y := by
    have hh : pureTensor S (axis 0) X Y =
        axis 0 (colour X Y i) * pureTensor (S.erase i) (axis 0) X Y :=
      (mul_prod_erase _ _ hi).symm
    rw [Pi.add_apply,Pi.add_apply,hh,mark_eq hi,add_mul]
  have hi' : i ∉ S.erase i := notMem_erase _ _
  have hx (X Y : Edge) : (f * (pureTensor S (axis 0) + mark S (axis 0) (tangent 1) i)) X Y =
      f X Y * ((axis 0 (colour X Y i) + tangent 1 (colour X Y i)) *
        pureTensor (S.erase i) (axis 0) X Y) := by
    change f X Y * _ = _
    rw [he]
  rw [hx,hx,hx]
  simp only [colour, hiA, hiD, mem_insert_self, ite_true, ite_false, axis_tangent.1,
    axis_tangent.2.1,axis_tangent.2.2,first_axis,chi_ignore hi',Pi.smul_apply,Pi.mul_apply,
    smul_eq_mul,markDiff]
  ring

theorem Sym.tag_sum (hf : Sym f) (hs : S ⊆ V) (hn : 0 < #S) :
    proj V f S + tag V f S = (#S : ℝ)⁻¹ *
      ∑ i ∈ S, sd (p 3) * proj (V.erase i) (markDiff i f) (S.erase i) := by
  rw [hf.marked,bend,ip_smul',ip_sum']
  have he := sum_congr (s₁ := S) rfl (fun i hi => mark_projection hi hs f)
  rw [← he,sum_add_distrib,sum_const,nsmul_eq_mul,mul_add,
    inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']

end
end FixT.Three
