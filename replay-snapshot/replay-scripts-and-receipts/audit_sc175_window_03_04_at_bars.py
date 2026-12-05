"""Read back the dedicated continuous SC175 theorem and its audited numeric import."""
from pathlib import Path
import time

import stage_two_more_sc175_windows as runner
from continue_proofs_dec03 import t

runner.module = 'SC175Consumer.RecoveredBarsThreeFour'
runner.name = Path(*runner.module.split('.'))
runner.group = 'NoFourMUBs.KernelAtlas.X.SC175.AuditCover.ThreeFour'
runner.result = t/'sc175-cell03-04-continuous-receipt.json'
runner.key = 'sc175-window-03-04-at-published-radii'
log, mark = (t/(runner.key+suffix) for suffix in ('.log','.exit'))
until = time.monotonic() + 86400
while not (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns):
    if time.monotonic() >= until:
        raise SystemExit('Continuous theorem still pending after one day')
    time.sleep(20)
assert mark.read_text().strip()=='0', log
canonical = t.parent/'mub6-fourier-sc175-20261204/pursuits/mub6/notes/sc175-cell03-04.json'
numeric = runner.read(canonical)
assert numeric['theorem']=='NoFourMUBs.KernelAtlas.X.SC175.sub2_3_4'
runner.record({(3,4):('Cell03_04',numeric)})
