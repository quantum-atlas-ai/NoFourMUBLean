"""Wait for the earlier mixed core check and retry after splitting its long literal."""
from pathlib import Path
import time

from continue_proofs_dec03 import build, t

key = 'group00-2346-core-exact-mixed-projection'
log, result = (t/(key+suffix) for suffix in ('.log','.exit'))
while not (result.is_file() and result.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    time.sleep(15)
if result.read_text().strip()!='0':
    assert 'MixedChannelData2346.lean:47' in log.read_text()
    build(key,t/'group00-geometry-qa',['MUB6Joint.PilotBox.MixedProjectionLiteral2346'],4)
