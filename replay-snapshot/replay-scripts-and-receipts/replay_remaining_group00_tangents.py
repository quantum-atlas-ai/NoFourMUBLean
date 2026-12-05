"""Validate the three remaining Group00 tangents after the current 2346 build."""

import time

from continue_proofs_dec03 import build, t
from stage_remaining_group00_tangents import emit


if __name__ == "__main__":
    gates = ("group00-2346-complete-physical-jets-dependency-chain",
             "group00-original-2346-frobenius-jet-bounds-kernel")

    def ended(gate):
        log = t / (gate + ".log")
        status = t / (gate + ".exit")
        return (log.is_file() and status.is_file() and
                status.stat().st_mtime_ns >= log.stat().st_mtime_ns)

    while not any(map(ended, gates)):
        time.sleep(30)

    emit()
    for seed in (2569, 2598, 2634):
        build(f"group00-original-{seed}-tangent-kernel", t / "group00-geometry-qa",
              [f"MUB6Joint.PilotBox.TangentControl{seed}"], 4)
