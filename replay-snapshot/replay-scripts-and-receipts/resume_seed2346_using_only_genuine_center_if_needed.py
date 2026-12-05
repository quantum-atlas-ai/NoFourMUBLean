"""Drop an unused stored-Gram subproof if it blocks the continuation on the actual center."""
from pathlib import Path
import time
from shutil import copy2
from continue_proofs_dec03 import build, strict, t

key = 'group00-2346-real-direct-continuation-center-contract-kernel'
root = strict / '.lake/mub6-joint/work/package'
marker, log = (t / (key + suffix) for suffix in ('.exit','.log'))
while not (marker.exists() and log.exists() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns):
    time.sleep(20)
if marker.read_text().strip() == '0':
    raise SystemExit('The existing exact-center continuation passed.')
failure = log.read_text()
if 'Stored2346' not in failure:
    raise SystemExit('The prior build ended outside the unused frozen Gram dependency.')
source = root / 'MUB6Joint/PilotBox/ActualDirect2346.lean'
archive = t / 'earlier-interrupted-builds' / 'ActualDirect2346-with-stored-gram.lean'
if not archive.exists():
    copy2(source, archive)
text = source.read_text()
assert text.count('import MUB6Joint.PilotBox.Actual2346\n') == 1
assert text.count('near,_⟩ := Actual.seed2346 m') == 1
source.write_text(text.replace('import MUB6Joint.PilotBox.Actual2346\n','import MUB6Joint.PilotBox.ActualCenter2346\n')
    .replace('near,_⟩ := Actual.seed2346 m','near⟩ := ActualCenter2346.seed2346 m'))
build(key, root, ['MUB6Joint.PilotBox.ActualDirect2346'], 8)
