"""Repair namespace resolution or an unused frozen-Gram dependency after a real failed check."""
import re
from pathlib import Path
import time
from shutil import copy2
from continue_proofs_dec03 import build, strict, t

key = 'group00-2346-real-direct-continuation-center-contract-kernel'
root = strict / '.lake/mub6-joint/work/package'
marker, log = (t / (key + suffix) for suffix in ('.exit','.log'))
while not (marker.exists() and log.exists() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns):
    time.sleep(15)
if marker.read_text().strip() == '0':
    raise SystemExit('The original 2346 exact-center continuation passed.')
failure = log.read_text()
source = root / 'MUB6Joint/PilotBox/ActualDirect2346.lean'
prior = source.read_text()
current = prior
failed_dependency = re.search(r'^- MUB6Joint\.PilotGram\.Stored2346\s*$', failure, re.M) is not None
if failed_dependency:
    current = current.replace('import MUB6Joint.PilotBox.Actual2346\n','import MUB6Joint.PilotBox.ActualCenter2346\n')
    current = current.replace('near,_⟩ := Actual.seed2346 m','near⟩ := ActualCenter2346.seed2346 m')
if failed_dependency or re.search(r'^error: .*ActualDirect2346.lean:.*sourceAngles', failure, re.M):
    opening = 'open SourceEnclosure (sourceAngles)\n'
    if opening not in current:
        current = current.replace('open SourceChartCoordinates\n','open SourceChartCoordinates\n' + opening)
if current == prior:
    raise SystemExit(f'The continuation has a different Lean diagnostic in {log}')
archive = t / 'earlier-interrupted-builds' / 'ActualDirect2346-before-namespace-or-Gram-repair.lean'
if not archive.exists():
    copy2(source, archive)
source.write_text(current)
build(key, root, ['MUB6Joint.PilotBox.ActualDirect2346'], 8)
