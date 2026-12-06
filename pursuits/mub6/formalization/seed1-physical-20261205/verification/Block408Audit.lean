import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block408
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

theorem Block408Audit.checked : Rows 408 432 := Block408.checked

run_cmd do
  for name in #[``Block408.checked, ``Block408Audit.checked,
      ``Row408.checked,
      ``Row409.checked,
      ``Row410.checked,
      ``Row411.checked,
      ``Row412.checked,
      ``Row413.checked,
      ``Row414.checked,
      ``Row415.checked,
      ``Row416.checked,
      ``Row417.checked,
      ``Row418.checked,
      ``Row419.checked,
      ``Row420.checked,
      ``Row421.checked,
      ``Row422.checked,
      ``Row423.checked,
      ``Row424.checked,
      ``Row425.checked,
      ``Row426.checked,
      ``Row427.checked,
      ``Row428.checked,
      ``Row429.checked,
      ``Row430.checked,
      ``Row431.checked] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name} uses {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
