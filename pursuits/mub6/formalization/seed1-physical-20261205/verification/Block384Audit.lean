import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block384
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

theorem Block384Audit.checked : Rows 384 408 := Block384.checked

run_cmd do
  for name in #[``Block384.checked, ``Block384Audit.checked,
      ``Row384.checked,
      ``Row385.checked,
      ``Row386.checked,
      ``Row387.checked,
      ``Row388.checked,
      ``Row389.checked,
      ``Row390.checked,
      ``Row391.checked,
      ``Row392.checked,
      ``Row393.checked,
      ``Row394.checked,
      ``Row395.checked,
      ``Row396.checked,
      ``Row397.checked,
      ``Row398.checked,
      ``Row399.checked,
      ``Row400.checked,
      ``Row401.checked,
      ``Row402.checked,
      ``Row403.checked,
      ``Row404.checked,
      ``Row405.checked,
      ``Row406.checked,
      ``Row407.checked] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name} uses {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
