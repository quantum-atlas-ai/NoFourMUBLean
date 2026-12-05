"""Verify the mixed-atlas affine adapter under the task's exact new Qatlib lock."""
import json
from pathlib import Path
import subprocess
import time

from assemble_actual_sc175_upper_join import JOINT, NEW, package_manifest
from continue_proofs_dec03 import build, t
from retain_ordered_fourier_stage import read_audit

key = 'sc175-ordered-stage-with-shared-arithmetic'
log, exit_file = (t/(key + suffix) for suffix in ('.log','.exit'))
while not (exit_file.is_file() and log.is_file() and exit_file.stat().st_mtime_ns >= log.stat().st_mtime_ns):
    time.sleep(20)

core = 'MUB6Joint.Mixed.Core'
anchor = 'MUB6Joint.Mixed.SeedAnchor'
pin = '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
for root in (JOINT, NEW):
    locked, = [p['rev'] for p in package_manifest(root)['packages'] if p['name']=='Qatlib']
    assert locked==pin
    rh = subprocess.check_output(['git','-C',root/'.lake/packages/Qatlib','rev-parse','HEAD'],text=True).strip()
    assert rh==pin
module = JOINT/Path(*core.split('.')).with_suffix('.lean')
assert module.read_bytes()==(t/'DirectAffineConsumer.lean').read_bytes()
build('mub6-mixed-affine-core-and-seed-anchor-new-lock', JOINT, [core, anchor], 8)
prefix = 'NoFourMUBs.SeedAtlas.Mixed.'
audit = {
    'qatlib': pin,
    'affine_adapter': read_audit(JOINT,core,prefix+'LocalMethod.ofAffine'),
    'seed_exclusion': read_audit(JOINT,core,prefix+'SeedBallCert.excludes'),
    'conditional_endpoint': read_audit(JOINT,anchor,prefix+'greatest_from_seed'),
}
(t/'mub6-new-lock-mixed-affine-core.json').write_text(json.dumps(audit,indent=2)+'\n')
print('Audited the same affine adapter and conditional endpoint on the new lock.')
