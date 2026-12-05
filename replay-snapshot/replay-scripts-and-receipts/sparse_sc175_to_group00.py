"""Use the checked row-wise physical tests in the four actual SC175 placements."""
from pathlib import Path
import json
import time

from continue_proofs_dec03 import build, done, t, w

release = t / 'sc175-factored-release'
source = t / 'portable-sc175-physical-rows-1204'
canonical = w / '.lake/mub6-upstream'
joint = w / '.lake/mub6-joint/work/package'
base = Path('kernel_atlas/lean/KernelAtlas/X/SC175')
module = 'KernelAtlas.X.SC175.'
original = 'fourier-source-group00-direct-exclusion'
samples = 'portable-sc175-first-and-last-physical-rows'


def install(path, contents):
    """Install a candidate source beside the existing route after checking it has no conflicting owner."""
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != contents:
            raise ValueError(f'conflicting source {path}')
    else:
        path.write_bytes(contents)


def check_success(key):
    """Identify a finished and fresh Lean build, retaining its full log on failure."""
    status = t / (key + '.exit')
    log = t / (key + '.log')
    if not status.exists() or status.stat().st_mtime_ns < log.stat().st_mtime_ns:
        return False
    if not done(key):
        raise RuntimeError(f'kernel validation of {key} needs repair')
    return True


while not done(original) and not check_success(samples):
    assembly = t / 'portable-sc175-edge-assembly.exit'
    if assembly.exists():
        check_success('portable-sc175-edge-assembly')
    time.sleep(20)
if done(original):
    raise SystemExit('The original stage already excludes all four published enclosures.')

for lo in range(0, 408, 24):
    if done(original):
        raise SystemExit('The original stage already excludes all four published enclosures.')
    name = f'Block{lo:03d}'
    build('portable-sc175-physical-' + name, release, [module + 'PhysicalRows.' + name], 4)
build('portable-sc175-actual-edge-table', release, [module + 'PhysicalRows.All'], 6)
for path in sorted(source.rglob('*.lean')):
    rel = path.relative_to(source)
    if path.read_bytes() != (release / rel).read_bytes():
        raise ValueError(f'checked source changed during the row replay: {rel}')
    install(canonical / rel, path.read_bytes())
for name in ('Rows2', 'L2Data', 'T2Data', 'Data'):
    path = (base / name).with_suffix('.lean')
    if (canonical / path).read_bytes() != (release / path).read_bytes():
        raise ValueError(f'physical data mismatch for {path}')
relative = Path('MUB6Joint/Mixed/FourPlacedExclusion.lean')
text = (joint / relative).read_text()
imports = 'import KernelAtlas.X.SC175.PilotSlabBars\nimport KernelAtlas.X.SC175.StageC2'
stage = 'let C := stageC2 (Rat.cast_nonneg.mpr (by decide +kernel)) PilotSlabs.source_op le_rfl le_rfl le_rfl le_rfl le_rfl'
assert text.count(imports) == text.count(stage) == 1
text = text.replace(imports, 'import KernelAtlas.X.SC175.SparseStageC')
text = text.replace(stage, 'let C := SparseEdges.stage_at_bars')
text = text.replace('namespace MUB6Joint.MixedFourier.SourceTube', 'namespace MUB6Joint.MixedFourier.SourceTube.Sparse')
text = text.replace('end MUB6Joint.MixedFourier.SourceTube', 'end MUB6Joint.MixedFourier.SourceTube.Sparse')
install(joint / relative.with_name('FourPlacedSparse.lean'), text.encode())
build('fourier-source-group00-sparse-exclusion', joint, ['MUB6Joint.Mixed.FourPlacedSparse'], 10)
