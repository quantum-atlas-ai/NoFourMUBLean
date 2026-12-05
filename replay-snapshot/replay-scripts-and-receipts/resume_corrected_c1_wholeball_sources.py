"""Rebuild the matched chart consumer with the audited analytic dependency closure."""

from collections import deque
import json
from pathlib import Path
import re
import time

from continue_proofs_dec03 import build, t
delivered=t.parent/'mub6-fourier-sc175-20261204'
warm=t/'group00-geometry-qa'
strict=t.parent/'mub6-fourier-strict-20261203'
package=strict/'.lake/mub6-joint/work/package'
key='corrected-published-ball-matched-c1-current-source'
mark=t/(key+'.exit')
log=t/(key+'.log')
while not mark.is_file() or mark.stat().st_mtime < log.stat().st_mtime:
    time.sleep(15)
if mark.read_text().strip()=='0':
    raise SystemExit(0)
assert 'Unknown identifier `MatchedPhaseError.phase_error_of_frame_le`' in log.read_text()

prefix='QatlibOpenQuestions.OpenQuestions.MUB6.'
pending=deque(prefix+x for x in ('SeedAtlasSignedEnclosure','SeedAtlasSideGerm','SeedAtlasCenterGauge'))
imports=re.compile(r'^(?:(?:public|private|meta|all) )*import (QatlibOpenQuestions\.[\w.]+)',re.M)
seen=set()
changed=[]
while pending:
    module=pending.popleft()
    if module in seen:
        continue
    seen.add(module)
    rel=Path(*module.split('.')).with_suffix('.lean')
    src=warm/rel
    if not src.exists():
        continue
    expected=src.read_bytes()
    pending.extend(imports.findall(expected.decode()))
    dest=strict/rel
    if dest.exists() and dest.read_bytes()==expected:
        continue
    assert (delivered/rel).read_bytes()==expected, module
    dest.parent.mkdir(parents=True,exist_ok=True)
    temporary=dest.with_suffix('.lean.pending-analytic-deps')
    temporary.write_bytes(expected)
    temporary.replace(dest)
    changed.append(module)
assert prefix+'SeedAtlasMatchedPhaseError' in changed
print('Synchronized audited sources:',', '.join(changed),flush=True)
build('corrected-published-ball-matched-c1-exact-analytic-deps',package,
      ['MUB6Joint.SideSigns.CorrectedCharts'],8)
