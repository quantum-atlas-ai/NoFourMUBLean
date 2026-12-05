"""Check the exact projection in Lean core and bind it to the actual mixed Gram matrix."""
import time

from continue_proofs_dec03 import build, t
from stage_lean_core_mixed_projection import stage

root = t/'group00-geometry-qa'
prefix = 'MUB6Joint.PilotBox.'
gate = 'group00-original-2346-factored-mixed-channel-check-kernel'


def verified(key):
    out, log = (t/(key+suffix) for suffix in ('.exit','.log'))
    return (out.is_file() and log.is_file() and out.stat().st_mtime_ns>=log.stat().st_mtime_ns
            and out.read_text().strip()=='0')


stage(2346)
build('group00-2346-core-exact-mixed-projection', root, [prefix+'MixedProjectionLiteral2346'], 3)
while not verified(gate):
    time.sleep(25)
build('group00-2346-core-mixed-projection-in-physical-gram', root, [prefix+'CoreMixedBinding2346'], 6)
