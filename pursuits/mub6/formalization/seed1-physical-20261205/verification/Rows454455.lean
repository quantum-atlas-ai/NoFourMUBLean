import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row454
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row455
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

example : Rows 454 456 := join Row454.checked Row455.checked

#print axioms Row454.checked
#print axioms Row455.checked

run_cmd do
  for decl in #[``Row454.checked, ``Row455.checked] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
