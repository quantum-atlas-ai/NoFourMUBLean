"""Check projection entries before running the independent Frobenius norm rows."""
import time

from continue_proofs_dec03 import build, t

root=t/'group00-geometry-qa'
prefix='MUB6Joint.PilotBox.'
gate='group00-original-2346-factored-mixed-channel-check-kernel'

build('group00-2346-split-exact-mixed-projection',root,
      [prefix+'SplitMixedProjectionLiteral2346'],4)
build('group00-2346-split-exact-mixed-mass',root,
      [prefix+'FrobeniusSplitRowsMixed2346'],4)
while True:
    status, log=(t/(gate+suffix) for suffix in ('.exit','.log'))
    if (status.is_file() and log.is_file() and status.stat().st_mtime_ns>=log.stat().st_mtime_ns
            and status.read_text().strip()=='0'):
        break
    time.sleep(25)
build('group00-2346-split-exact-mixed-physical-binding',root,
      [prefix+'SplitMixedBinding2346'],6)
