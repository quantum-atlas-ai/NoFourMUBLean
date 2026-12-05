"""Validate all Group00 analytic bounds and consume each original atlas slot."""

import time

from continue_proofs_dec03 import build, t
from replay_remaining_group00_continuations import FROM, TO, SEEDS, local_closure
from stage_remaining_group00_ball_jets import stage


def wait_for(key):
    log, result = (t / (key + suffix) for suffix in (".log", ".exit"))
    while not (result.is_file() and log.is_file() and result.stat().st_mtime_ns >= log.stat().st_mtime_ns
               and result.read_text().strip() == "0"):
        time.sleep(30)


if __name__ == "__main__":
    wait_for("group00-certified-original-2346-closed-ball-kernel")
    wait_for("group00-original-other-three-direct-continuations")
    stage()
    for _, seed in SEEDS:
        root = f"MUB6Joint.PilotBox.CertifiedBallJets{seed}"
        build(f"group00-original-{seed}-physical-jet-bounds", FROM, [root], 8)
        local_closure([root])
    build("group00-all-original-balls-and-atlas-indices", TO, ["MUB6Joint.PilotBox.CertifiedGroup00"], 8)
