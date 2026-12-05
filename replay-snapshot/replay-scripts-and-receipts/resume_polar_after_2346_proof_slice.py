"""Return the shared slot after the current seed's complete local dependency pass."""
from pathlib import Path
from shutil import copy2
import time

from continue_proofs_dec03 import e, r, script, t, w

proofs = ('group00-2346-complete-physical-jets-dependency-chain',
          'group00-original-2346-frobenius-jet-bounds-kernel')
name = 'later-boundary-spheres'


def exited(key):
    status, log = (t / (key + suffix) for suffix in ('.exit', '.log'))
    return status.exists() and log.exists() and status.stat().st_mtime_ns >= log.stat().st_mtime_ns


while not any(map(exited, proofs)):
    time.sleep(30)
previous = t / 'polar-local-batch27.log'
if previous.exists() and not (t / 'polar-local-batch27-receipt.json').exists():
    archive = t / 'earlier-interrupted-builds'
    copy2(previous, archive / ('polar-local-batch27-2346-handoff-' + str(time.time_ns()) + '.log'))
script(name, 'resume_boundary_caps', w, r, t, e)
