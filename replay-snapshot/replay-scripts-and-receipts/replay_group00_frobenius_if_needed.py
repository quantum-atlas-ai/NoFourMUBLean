"""Check the same original 2346 ball with the less expensive Frobenius route if needed."""

from pathlib import Path
import sys
import time

from continue_proofs_dec03 import t, build
from replay_remaining_group00_continuations import FROM, TO, local_closure

DIRECT = "group00-2346-complete-physical-jets-dependency-chain"
SCALAR = "group00-four-original-frobenius-scalar-budget-kernel"


def wait(key):
    log, mark = (t / (key + suffix) for suffix in (".log", ".exit"))
    while not (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        time.sleep(20)
    return int(mark.read_text())


if __name__ == "__main__":
    gate = sys.argv[1] if len(sys.argv) > 1 else DIRECT
    if wait(gate) == 0:
        print("The direct coefficient proof passed for 2346.", flush=True)
        raise SystemExit(0)
    if wait(SCALAR) != 0:
        raise RuntimeError("The Frobenius scalar replay needs repair.")
    analytic = "MUB6Joint.PilotBox.FrobeniusCertifiedBallJets2346"
    build("group00-original-2346-frobenius-jet-bounds-kernel", FROM, [analytic], 6)
    local_closure([analytic])
    consumer = "MUB6Joint.PilotBox.FrobeniusCertifiedMatched2346"
    modules = local_closure([consumer], match_existing=False)
    assert analytic in modules
    build("group00-original-2346-frobenius-ball-and-atlas-kernel", TO, [consumer], 6)
    for seed in (2569, 2598, 2634):
        if wait(f"group00-original-{seed}-tangent-kernel") != 0:
            raise RuntimeError(f"The published tangent proof for {seed} needs repair.")
        analytic = f"MUB6Joint.PilotBox.FrobeniusCertifiedBallJets{seed}"
        build(f"group00-original-{seed}-frobenius-jet-bounds-kernel", FROM, [analytic], 6)
        local_closure([analytic])
    group_consumer = "MUB6Joint.PilotBox.FrobeniusCertifiedGroup00"
    local_closure([group_consumer], match_existing=False)
    build("group00-frobenius-all-original-balls-and-atlas-indices", TO, [group_consumer], 8)
