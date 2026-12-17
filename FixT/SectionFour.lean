module

public import FixT.SectionForm

@[expose] public section
namespace FixT.Cap
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem four_checks :
    let P := sectionForm (p 3) (baseMass 3) (1-x 3) (odds 3) (rho 3)
    Checks P (p 3) (62/100) (54/100) (32/100) := by
  norm_num [rho,odds,baseMass,x,p,q]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_⟩⟩ <;>
    norm_num [sectionForm,Form.Uy,Form.Uyy,Form.Uyb,Form.topLine,z]
end FixT.Cap
