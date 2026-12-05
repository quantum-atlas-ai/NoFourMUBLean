"""Replay the complete checked closed-ball theorem in the strict joint environment."""
import re
import time
from pathlib import Path
from shutil import copy2

from continue_proofs_dec03 import build, strict, t


def verified(key):
    status = t / (key + '.exit')
    log = t / (key + '.log')
    return status.is_file() and log.is_file() and \
        status.stat().st_mtime >= log.stat().st_mtime and status.read_text().strip() == '0'


geometry = t / 'group00-geometry-qa'
joint = strict / '.lake/mub6-joint/work/package'
jet_results = ('group00-certified-original-2346-center-jet-bounds-kernel',
               'group00-2346-complete-physical-jets-dependency-chain')
actual_center = 'group00-2346-real-direct-continuation-center-contract-kernel'
while not (any(map(verified, jet_results)) and verified(actual_center)):
    time.sleep(30)

seen = set()


def synchronize(module):
    if module in seen:
        return
    seen.add(module)
    if not module.startswith('MUB6Joint.'):
        return
    relative = Path(*module.split('.')).with_suffix('.lean')
    source, dest = geometry / relative, joint / relative
    path = source if source.is_file() and module != entry else dest
    for dep in re.findall(r'^import\s+([\w.]+)', path.read_text(), re.M):
        if dep.startswith('MUB6Joint.'):
            synchronize(dep)
    if path != dest:
        if dest.exists() and dest.read_bytes() != source.read_bytes():
            raise RuntimeError(f'conflicting closed ball input: {relative}')
        if not dest.exists():
            dest.parent.mkdir(exist_ok=True, parents=True)
            copy2(source, dest)


entry = 'MUB6Joint.PilotBox.CertifiedActual2346'
start = 'MUB6Joint.PilotBox.CertifiedBallJets2346'
synchronize(start)
build('group00-certified-original-2346-closed-ball-kernel', joint, [entry], 8)
