import MUB6Joint.Mixed.Group00FromCheckedRoots
import Lean.Util.CollectAxioms

set_option autoImplicit false

open MUB6Joint.MixedFourier.SourceTube

#check original_affine
#check atlas_at_pilot
#check greatest_from_roots
#print axioms original_affine
#print axioms atlas_at_pilot
#print axioms greatest_from_roots

run_cmd do
  for target in #[``original_affine, ``atlas_at_pilot, ``greatest_from_roots] do
    for ax in ← Lean.collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{target} uses {ax}"
