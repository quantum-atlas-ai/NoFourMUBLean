import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block288
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

theorem Block288Audit.checked : Rows 288 312 := Block288.checked

run_cmd do
  for name in #[``Block288.checked, ``Block288Audit.checked,
      ``Row288.checked,
      ``Row289.checked,
      ``Row290.checked,
      ``Row291.checked,
      ``Row292.checked,
      ``Row293.checked,
      ``Row294.checked,
      ``Row295.checked,
      ``Row296.checked,
      ``Row297.checked,
      ``Row298.checked,
      ``Row299.checked,
      ``Row300.checked,
      ``Row301.checked,
      ``Row302.checked,
      ``Row303.checked,
      ``Row304.checked,
      ``Row305.checked,
      ``Row306.checked,
      ``Row307.checked,
      ``Row308.checked,
      ``Row309.checked,
      ``Row310.checked,
      ``Row311.checked] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name} uses {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
