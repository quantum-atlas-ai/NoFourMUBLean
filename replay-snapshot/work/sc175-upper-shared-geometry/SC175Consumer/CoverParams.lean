import SC175Consumer.Params.Columns
import SC175Consumer.Params.Scalars
import SC175Consumer.Params.Level0
import SC175Consumer.Params.Level1
import SC175Consumer.Params.Level2
import SC175Consumer.Params.Level3
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.CoverParams
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Assemble the original SC175 tangent parameters from disjoint integer and rational checks. -/
theorem t2parOK : T2ParOK cfg pq t2cfg tq2 := by
  obtain ⟨ke,eZ,den,hor,normal⟩ := scalar_bounds
  exact ⟨ke,eZ,den,hor,normal,columns,level0,level1,level2,level3⟩

#print axioms t2parOK
run_cmd do
  for n in [``t2parOK, ``nonnegative_bar] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.CoverParams
