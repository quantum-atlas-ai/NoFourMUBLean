"""Consume the small-row arithmetic checks in the physical operator interface."""

import time

from continue_proofs_dec03 import build, t

first = "group00-2346-rowwise-integer-frobenius-mixed"


def wait_for_result(key):
    log, status = (t / (key + ext) for ext in (".log", ".exit"))
    while not (log.is_file() and status.is_file() and status.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        time.sleep(20)
    if status.read_text().strip() != "0":
        raise RuntimeError(f"See the kernel diagnostics in {log}")


if __name__ == "__main__":
    geometry = t / "group00-geometry-qa"
    wait_for_result(first)
    namespace = "MUB6Joint.PilotBox."
    build("group00-2346-rowwise-mixed-operator-kernel", geometry,
          [namespace+"FrobeniusRowOperatorMixed2346"], 4)
    build("group00-2346-rowwise-remaining-integer-masses-kernel", geometry,
          [namespace+"FrobeniusRows"+k+"2346" for k in ("Cubic","Quartic","QJac")], 2)
    build("group00-2346-rowwise-remaining-operators-kernel", geometry,
          [namespace+"FrobeniusRowOperator"+k+"2346" for k in ("Cubic","Quartic","QJac")], 4)
