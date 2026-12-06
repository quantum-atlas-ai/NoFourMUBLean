import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block432
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

theorem Block432Audit.checked : Rows 432 456 :=
  Block432.checked

run_cmd
  for name in #[``Block432.checked, ``Block432Audit.checked,
      ``Row432.checked,
      ``Row433.checked,
      ``Row434.checked,
      ``Row435.checked,
      ``Row436.checked,
      ``Row437.checked,
      ``Row438.checked,
      ``Row439.checked,
      ``Row440.checked,
      ``Row441.checked,
      ``Row442.checked,
      ``Row443.checked,
      ``Row444.checked,
      ``Row445.checked,
      ``Row446.checked,
      ``Row447.checked,
      ``Row448.checked,
      ``Row449.checked,
      ``Row450.checked,
      ``Row451.checked,
      ``Row452.checked,
      ``Row453.checked,
      ``Row454.checked,
      ``Row455.checked] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name} uses {axs}"
    for axiomName in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {name}"
