import KernelAtlas.Seed1Check.PhysicalPairs.Rows.Block360
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs

theorem Block360Audit.checked : Rows 360 384 := Block360.checked

run_cmd do
  for name in #[``Block360.checked, ``Block360Audit.checked,
      ``Row360.checked,
      ``Row361.checked,
      ``Row362.checked,
      ``Row363.checked,
      ``Row364.checked,
      ``Row365.checked,
      ``Row366.checked,
      ``Row367.checked,
      ``Row368.checked,
      ``Row369.checked,
      ``Row370.checked,
      ``Row371.checked,
      ``Row372.checked,
      ``Row373.checked,
      ``Row374.checked,
      ``Row375.checked,
      ``Row376.checked,
      ``Row377.checked,
      ``Row378.checked,
      ``Row379.checked,
      ``Row380.checked,
      ``Row381.checked,
      ``Row382.checked,
      ``Row383.checked] do
    let axs ← Lean.collectAxioms name
    Lean.logInfo m!"{name} uses {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
