from continue_proofs_dec03 import build, t

project = t / 'sc175-upper-four-source-joint-70cd56c9'
module = 'MUB6Joint.Mixed.Group00ReleasedAudit'
path = project / 'MUB6Joint/Mixed/Group00ReleasedAudit.lean'
source = """import MUB6Joint.Mixed.Group00FromCheckedRoots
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
"""
if not path.exists() or path.read_text() != source:
    path.write_text(source)
build('group00-exact-root-and-atlas-declarations-audited-on-70cd56', project, [module], 4)
