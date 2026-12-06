import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row452
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row453
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row454
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row455
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.Verification

open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

/-- Assemble the four independently checked released rows without rerunning their tests. -/
theorem rows_452_456 : Rows 452 456 :=
  join (join (join Row452.checked Row453.checked) Row454.checked) Row455.checked

#print axioms Row452.checked
#print axioms Row453.checked
#print axioms Row454.checked
#print axioms Row455.checked
#print axioms rows_452_456

run_cmd do
  for decl in #[``Row452.checked, ``Row453.checked, ``Row454.checked,
      ``Row455.checked, ``rows_452_456] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected assumption {ax} in {decl}"

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs.Verification
