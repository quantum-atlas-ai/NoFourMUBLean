import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block336
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

theorem Block336Audit.checked : Rows 336 360 := Block336.checked

run_cmd do
  for name in #[``Block336.checked, ``Block336Audit.checked,
      ``Row336.checked,
      ``Row337.checked,
      ``Row338.checked,
      ``Row339.checked,
      ``Row340.checked,
      ``Row341.checked,
      ``Row342.checked,
      ``Row343.checked,
      ``Row344.checked,
      ``Row345.checked,
      ``Row346.checked,
      ``Row347.checked,
      ``Row348.checked,
      ``Row349.checked,
      ``Row350.checked,
      ``Row351.checked,
      ``Row352.checked,
      ``Row353.checked,
      ``Row354.checked,
      ``Row355.checked,
      ``Row356.checked,
      ``Row357.checked,
      ``Row358.checked,
      ``Row359.checked] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name} uses {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
