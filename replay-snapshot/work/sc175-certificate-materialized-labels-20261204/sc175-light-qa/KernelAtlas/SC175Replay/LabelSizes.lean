import KernelAtlas.SC175Replay.Data
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000

namespace NoFourMUBs.KernelAtlas.X.SC175.ReplayLabelSizes

/-- The exact label list used by the arithmetic replay has 408 entries. -/
theorem count : labs2.length = 408 := rfl

/-- Every original label has the strict small-radius bound used by Stage C. -/
theorem small : labs2.all (fun label => Nat.blt (10 * label.sn) (2^30)) = true := by decide +kernel

#print axioms count
#print axioms small
run_cmd do
  for decl in [``count, ``small] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ReplayLabelSizes
