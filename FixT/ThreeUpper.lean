module

public import FixT.ThreeExpansion

/-!
# The upper bound for three colours

The gain from the two orthogonal tests is charged to the two actual pair
functions Q and P. At the empty support this gives the seven-state constant.
At every other support the signed gradient correction produces the reduced
quadratic form.
-/

@[expose] public section

open Finset LargeKT LargeKT.Bridge FixT.Cube
namespace FixT.Three
noncomputable section

variable {V S : Edge} {T : Table}

def gainQ (V : Edge) (T : Table) (S : Edge) :=
  gain V S (indQ T) (3*cb V T S + ck V T S) 0

def gainP (V : Edge) (T : Table) (S : Edge) :=
  gain V S (indP T) (6*cb V T S) (12*cb V T S + 6*ck V T S)

def account (V : Edge) (T : Table) (S : Edge) :=
  mainTerm V T S + orthTerm V T S + gainQ V T S + gainP V T S

def modeValue (V : Edge) (T : Table) (S : Edge) :=
  account V T S + gradient V T S

def modeError (V : Edge) (T : Table) (S : Edge) :=
  penalty #S (cb V T S) (ck V T S) (cq V T S) (cp V T S)

def energy (V : Edge) (T : Table) := ∑ S ∈ V.powerset.erase ∅, modeValue V T S

theorem empty_moments (h : Standard 3 V T) :
    cb V T ∅ = meanB (law V T) ∧ ck V T ∅ = meanK (law V T) ∧
    avg V (indQ T) = meanQ (law V T) ∧ avg V (indP T) = meanP (law V T) := by
  obtain ⟨hB,hK,hQ,hP,_⟩ := law_moments h.legal h.nested
  rw [cb,ck,coeff_empty,coeff_empty,hB,hK,hQ,hP]
  refine ⟨rfl,rfl,?_,?_⟩
  · apply bern_congr
    intro A _
    exact bern_mul (1/2) (V \ A) (indB T A) (indB T)
  · rw [avg_sum_rows]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨ha,hd⟩ := mem_partitions.mp hs
    have hd' := hd.trans (sdiff_subset ..)
    simp only [P,word,pairP,high_level,pos_level h.nested _ ha,pos_level h.nested _ hd']
    rfl

theorem actual_score (h : Standard 3 V T) :
    score (law V T) = T.value 3 V := by
  obtain ⟨hB,hK,_⟩ := law_moments h.legal h.nested
  rw [score,hB,hK,Table.value,show x 3 = 5/9 by norm_num [x,q]]

theorem empty_account (h : Standard 3 V T) :
    account V T ∅ = constantTerm (law V T) := by
  obtain ⟨hB,hK,hQ,hP⟩ := empty_moments h
  simp only [account,mainTerm,orthTerm,gainQ,gainP,gain_empty,cq,cp,proj_empty,outer_empty,
    hB,hK,hQ,hP,card_empty,corr,pow_zero,constantTerm,constant,integrand]
  ring

theorem total_account (h : Standard 3 V T) :
    ∑ S ∈ V.powerset, account V T S ≤ meanR (law V T) := by
  simp only [account,sum_add_distrib,orth_sum h.nested,add_zero,mean_raw h,raw_expansion]
  exact add_le_add (add_le_add le_rfl
    (gain_total V (indQ T) (fun S => 3*cb V T S + ck V T S) (fun _ => 0)))
    (gain_total V (indP T) (fun S => 6*cb V T S) (fun S => 12*cb V T S + 6*ck V T S))

theorem mode_reduction (hs : S ⊆ V) (hn : 0 < #S) (T : Table) :
    8 * alpha (corr #S) * modeValue V T S =
      reduced (corr #S) (omega (corr #S) #S) (cb V T S) (ck V T S) (cq V T S) (cp V T S) := by
  have hq := gain_eq hs hn (indQ T) (3*cb V T S + ck V T S) 0
  have hp := gain_eq hs hn (indP T) (6*cb V T S) (12*cb V T S + 6*ck V T S)
  rw [(symQ T).shared] at hq
  rw [(symP T).shared] at hp
  unfold modeValue account mainTerm orthTerm gradient reduced base termD gainQ gainP tag outer cq cp
  linarith only [hq,hp]

theorem mode_gap (hs : S ∈ V.powerset.erase ∅) (T : Table) :
    0 ≤ modeValue V T S ∧ modeError V T S ≤ 50 * modeValue V T S := by
  obtain ⟨hne,hsub⟩ := mem_erase.mp hs
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have h := reduced_gap hp (cb V T S) (ck V T S) (cq V T S) (cp V T S)
  rw [← mode_reduction (mem_powerset.mp hsub) hp T] at h
  have h0 : 0 ≤ modeValue V T S := by
    apply nonneg_of_mul_nonneg_right _ (alpha_bounds hp).1
    linarith only [h, penalty_nonneg #S (cb V T S) (ck V T S) (cq V T S) (cp V T S)]
  refine ⟨h0,?_⟩
  unfold modeError
  linarith only [h,mul_le_mul_of_nonneg_right (alpha_bounds hp).2 h0]

theorem estimate (h : Standard 3 V T) : Estimate (law V T) (energy V T) := by
  refine ⟨law_probability ..,sum_nonneg fun S hs => (mode_gap hs T).1,?_⟩
  have ht := total_account h
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset V)),empty_account h] at ht
  rw [energy]
  simp only [modeValue,sum_add_distrib]
  linarith only [ht,gradient_nonpos h]

theorem total_gap (h : Standard 3 V T) :
    ∑ S ∈ V.powerset.erase ∅, modeError V T S ≤ 23800 * (5/9 - T.value 3 V) := by
  have he := (estimate h).energy
  rw [actual_score h,energy] at he
  refine (sum_le_sum fun S hs => (mode_gap hs T).2).trans ?_
  rw [← mul_sum]
  linarith only [he]

theorem upper : Upper 3 := by
  apply upper_of_standard (by decide)
  intro V T h
  rw [← actual_score h,show x 3 = 5/9 by norm_num [x,q]]
  exact (estimate h).score_le

end
end FixT.Three
