import KernelAtlas.X.SC175.PhysicalParts.Cell04_03.Part005
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row454
import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Row455
import Lean.Util.CollectAxioms

/-! Import the outputs of the two independent replay workers in one environment. -/
set_option autoImplicit false
set_option warningAsError true

open NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

example : Rows 454 455 := Row454.checked
example : Rows 455 456 := Row455.checked

run_cmd do
  for name in #[``ok_root_10_1_10, ``ok_root_10_1_11_b10, ``Row454.checked, ``Row455.checked] do
    let axioms ← Lean.collectAxioms name
    Lean.logInfo m!"{name} uses {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
