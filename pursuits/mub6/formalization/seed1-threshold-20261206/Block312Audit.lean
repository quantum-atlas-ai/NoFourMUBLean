import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block312
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

theorem Block312Audit.checked : Rows 312 336 := Block312.checked

run_cmd do
  for name in #[``Block312.checked, ``Block312Audit.checked,
      ``Row312.checked,
      ``Row313.checked,
      ``Row314.checked,
      ``Row315.checked,
      ``Row316.checked,
      ``Row317.checked,
      ``Row318.checked,
      ``Row319.checked,
      ``Row320.checked,
      ``Row321.checked,
      ``Row322.checked,
      ``Row323.checked,
      ``Row324.checked,
      ``Row325.checked,
      ``Row326.checked,
      ``Row327.checked,
      ``Row328.checked,
      ``Row329.checked,
      ``Row330.checked,
      ``Row331.checked,
      ``Row332.checked,
      ``Row333.checked,
      ``Row334.checked,
      ``Row335.checked] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name} uses {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
