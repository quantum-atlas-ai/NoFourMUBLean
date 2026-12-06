import PilotScaledJoint32
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.KernelAtlas.Seed2Check.ScaledJoint.Audit
open NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels (original)

/-- Independent import of the original physical row decision for every checked hint pair. -/
theorem original_segment (k : Nat) (hk : k < 32) : original k = true := original_checked k hk

run_cmd do
  for d in [``NoFourMUBs.KernelAtlas.ScaledJoint.jointOBInt_eq,
      ``NoFourMUBs.KernelAtlas.ScaledJoint.jointUBInt_eq,
      ``NoFourMUBs.KernelAtlas.ScaledJoint.rowDecisionInt_eq,
      ``table_valid,``checked_fast,``original_checked,``original_segment] do
    let axs ← Lean.collectAxioms d
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
    Lean.logInfo m!"AX|{d}|{String.intercalate "," (axs.toList.map toString)}|"

end NoFourMUBs.KernelAtlas.Seed2Check.ScaledJoint.Audit
