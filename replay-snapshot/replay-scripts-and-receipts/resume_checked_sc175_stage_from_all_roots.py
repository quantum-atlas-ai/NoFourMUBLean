"""Build the exact all-roots stage once the finite arithmetic inputs are audited."""
from pathlib import Path
from shutil import copy2
import sys
import time

from continue_proofs_dec03 import build, t

stage_gate = sys.argv[1] if len(sys.argv) > 1 else 'sc175-stage-from-exact-published-cover'
keys = (stage_gate,
        'sc175-cover-from-audited-five-window-parameters',
        'sc175-all-original-root-pairs-light')
base = t / 'sc175-native-shared-geometry'
upper = t / 'sc175-upper-shared-geometry'
joint = t / 'sc175-upper-four-source-joint'
name = 'SC175Consumer/CoverFromAuditedParams.lean'


def verified(key):
    log, mark = t / (key + '.log'), t / (key + '.exit')
    return (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns
            and mark.read_text().strip() == '0')


while not all(map(verified, keys)):
    time.sleep(30)
assert (t / 'sc175-all-root-imports-from-both-replays.json').exists()
source, dest = base / name, upper / name
if dest.exists():
    assert dest.read_bytes() == source.read_bytes()
else:
    copy2(source, dest)
build('sc175-stage-from-all-checked-root-pairs', upper, ['SC175Consumer.StageFromAllRoots'], 8)
build('fourier-four-published-enclosures-via-checked-roots', joint,
      ['MUB6Joint.Mixed.FourPlacedFromAllRoots'], 8)
