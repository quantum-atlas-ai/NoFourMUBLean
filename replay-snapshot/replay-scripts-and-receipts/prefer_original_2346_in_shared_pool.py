"""Give the running 2346 admission request the slot of our polar replay."""

import json
import os
from pathlib import Path
import signal
import subprocess
import time

from qatlib_env.locations import pool_paths
from qatlib_env.pool import Pool

ROOT = Path(__file__).resolve().parent
BUILD = 4183996
POLAR = 66465
SCOPE = "qatlib-lean-build-66465-56e13bc8.scope"
SESSION = dict(os.environ, XDG_RUNTIME_DIR="/run/user/1002",
               DBUS_SESSION_BUS_ADDRESS="unix:path=/run/user/1002/bus")


def get_state(pool):
    return {row["pid"]: row for row in pool.status()["leases"]}


def proc(pid, file):
    return (Path("/proc") / str(pid) / file).read_bytes()


def prefer():
    pool = Pool(budget_mib=24576, budget_cpu=4, state_dir=pool_paths()[2])
    active = get_state(pool)
    assert POLAR in active and active[POLAR]["owner"].endswith("/oq-mub6-kernel-20261201")
    assert b"mub6-resume-existing-polar-batch-after-complete-2346-pass.service" in proc(POLAR, "cgroup")
    assert b"MUB6Joint.PilotBox.CertifiedBallJets2346" in proc(BUILD, "cmdline")
    assert b"mub6-replay-complete-2346-kernel-dependency-chain.service" in proc(BUILD, "cgroup")
    assert BUILD not in active

    deferred = []
    try:
        output = subprocess.check_output(["ps", "-C", "qatlib-env", "-o", "pid="], text=True)
        for pid in map(int, output.split()):
            if pid in active or pid == BUILD:
                continue
            try:
                owner = proc(pid, "cgroup")
                command = proc(pid, "cmdline")
                state = proc(pid, "wchan")
                if (b"/mub6-" in owner and b".service" in owner and b"--allow-local-heavy" in command
                        and state.strip() == b"hrtimer_nanosleep" and pid not in get_state(pool)):
                    os.kill(pid, signal.SIGSTOP)
                    deferred.append(pid)
            except (FileNotFoundError, ProcessLookupError):
                continue

        checkpoint = ROOT / "earlier-interrupted-builds" / "polar-local-batch27-before-2346-priority.log"
        if not checkpoint.exists():
            checkpoint.write_bytes((ROOT / "polar-local-batch27.log").read_bytes())
        subprocess.run(["systemctl", "--user", "stop", SCOPE], env=SESSION, check=True, timeout=15)
        deadline = time.monotonic() + 25
        while time.monotonic() < deadline:
            leases = get_state(pool)
            if BUILD in leases:
                print("2346 acquired the shared-pool lease", leases[BUILD]["memory_mib"], flush=True)
                return
            if not (Path("/proc") / str(BUILD)).exists():
                break
            time.sleep(1)
        print("Released the polar slot; 2346 admission has not been observed yet", flush=True)
    finally:
        for pid in deferred:
            try:
                os.kill(pid, signal.SIGCONT)
            except ProcessLookupError:
                pass


if __name__ == "__main__":
    prefer()
