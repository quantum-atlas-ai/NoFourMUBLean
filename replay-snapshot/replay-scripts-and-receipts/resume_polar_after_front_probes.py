"""Return the donated build slot to the boundary certificate replay after the front probes."""
import time

from continue_proofs_dec03 import e, r, script, t, w


def fresh_exit(key):
    status = t / (key + '.exit')
    log = t / (key + '.log')
    return (status.is_file() and log.is_file() and status.stat().st_mtime_ns >= log.stat().st_mtime_ns
            and status.read_text().strip() == '0')


# Limit the handoff so that the existing boundary coverage continues even if a probe needs repair.
deadline = time.monotonic() + 720
while time.monotonic() < deadline:
    if fresh_exit('group00-2346-genuine-second-residual-kernel'):
        break
    time.sleep(20)
script('later-boundary-spheres', 'resume_boundary_caps', w, r, t, e)
