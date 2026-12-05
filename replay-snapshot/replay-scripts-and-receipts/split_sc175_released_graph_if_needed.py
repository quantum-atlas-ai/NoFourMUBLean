"""Use the independent graph-index transport if the combined module exhausts memory."""
from pathlib import Path
from shutil import copy2
import time

from continue_proofs_dec03 import build, t

upper = t / 'sc175-upper-shared-geometry'
joint = t / 'sc175-upper-four-source-joint'
key = 'sc175-stage-from-exact-published-cover'
status, log = (t / (key + suffix) for suffix in ('.exit', '.log'))
path = Path('kernel_atlas/lean/KernelAtlas/X/SC175/ColorCertificate/Released.lean')

while not (status.exists() and log.exists() and status.stat().st_mtime_ns >= log.stat().st_mtime_ns):
    time.sleep(20)
if status.read_text().strip() == '0':
    raise SystemExit('The current released graph and stage consumer passed.')
tail = log.read_text().splitlines()[-30:]
if not any('Building KernelAtlas.X.SC175.ColorCertificate.Released' in line for line in tail):
    raise SystemExit('A different target failed inside the stage consumer.')
if not any('memory consumption' in line for line in tail):
    raise SystemExit('The released graph failure did not involve the memory limit.')
legal = '''import KernelAtlas.X.SC175.ColorCertificate.Six
import KernelAtlas.SC175Replay.Data
import SC175Consumer.GenericReleasedGraph

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
open NoFourMUBs.StageC

/-- Apply the checked six-vertex obstruction at the original label cardinality. -/
theorem noTwoReleased : NoTwoCliques (fun b d : Fin labs2.length => (oR2 b).testBit d = true)
    (fun b d : Fin labs2.length => (uR2 b).testBit d = true) :=
  cast_of_source_graph (show labs2.length = 408 from rfl) oR2 uR2 no_two_six

#print axioms noTwoReleased
end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
'''
source = upper / path
archived = t / 'earlier-interrupted-builds' / 'sc175-colored-graph-inline-cast.lean'
if not archived.exists():
    copy2(source, archived)
source.write_text(legal)
build(key, upper, ['SC175Consumer.StageFromCheckedCover'], 4)
build('fourier-four-original-source-exclusions-from-cover', joint, ['MUB6Joint.Mixed.FourPlacedFromCover'], 6)
