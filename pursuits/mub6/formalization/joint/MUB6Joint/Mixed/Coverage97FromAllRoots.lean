import MUB6Joint.Mixed.Coverage97FromRootChecks
import KernelAtlas.SC175Replay.AllRootChecks
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Checked97

/-- The checked roots discharge the finite premise of every published affine exclusion. -/
theorem excludes_affine_all (i : Fin charts.length) :
    (charts.get i).AffineExclusion :=
  excludes_affine NoFourMUBs.KernelAtlas.X.SC175.ReplayRoots.all_roots i

#print axioms excludes_affine_all
run_cmd do
  for ax in ← Lean.collectAxioms ``excludes_affine_all do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.Checked97
