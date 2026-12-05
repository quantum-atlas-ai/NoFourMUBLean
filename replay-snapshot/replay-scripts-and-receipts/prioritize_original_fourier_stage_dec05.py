"""Give the two original SC175 consumers the next eligible shared-pool slots."""

import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from time import monotonic, sleep

from continue_proofs_dec03 import e, env, t


target = set(sys.argv[1:]) or {
    'sc175-stage-from-finite-index-transport',
    'group00-four-enclosures-classified-on-106-original-windows',
}


def admission_started(key):
    log = t / (key + '.log')
    mark = log.with_suffix('.exit')
    return (
        log.is_file()
        and (
            'Running as unit: qatlib-lean-build-' in log.read_text()
            or (mark.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns)
        )
    )


def leases():
    command = [e, '--project', t / 'sc175-upper-shared-geometry', 'pool', 'status']
    status = json.loads(subprocess.check_output(command, env=env))
    return {item['pid'] for item in status['leases']}


def waiter(process):
    try:
        if (process / 'comm').read_text().strip() != 'qatlib-env':
            return None
        if (process / 'task' / process.name / 'children').read_text().strip():
            return None
        if (process / 'wchan').read_text().strip() != 'hrtimer_nanosleep':
            return None
        log = (process / 'fd/1').resolve()
        if log.parent != t or log.suffix != '.log':
            return None
        if log.stem in target or admission_started(log.stem):
            return None
        with log.open() as stream:
            # Admission may be preceded by the resource-estimate warning.
            if 'LOCAL_ADMISSION ' not in stream.read(16384):
                return None
        return log
    except (OSError, ValueError):
        return None


def main():
    stopped = {}
    pending = {key for key in target if not admission_started(key)}
    deadline = monotonic() + 480
    try:
        while pending and monotonic() < deadline and not any(map(admission_started, pending)):
            active = leases()
            for process in Path('/proc').glob('[0-9]*'):
                pid = int(process.name)
                if pid in active or pid in stopped:
                    continue
                log = waiter(process)
                if log is None:
                    continue
                try:
                    fd = os.pidfd_open(pid)
                except ProcessLookupError:
                    continue
                try:
                    if waiter(process) != log:
                        continue
                    signal.pidfd_send_signal(fd, signal.SIGSTOP)
                    stopped[pid] = fd
                    if admission_started(log.stem) or pid in leases():
                        signal.pidfd_send_signal(fd, signal.SIGCONT)
                        del stopped[pid]
                    else:
                        print('Deferred an unadmitted MUB6 request', log.stem, flush=True)
                except ProcessLookupError:
                    pass
                finally:
                    if pid not in stopped:
                        os.close(fd)
            sleep(4)
    finally:
        for fd in stopped.values():
            try:
                signal.pidfd_send_signal(fd, signal.SIGCONT)
            except ProcessLookupError:
                pass
            finally:
                os.close(fd)
        print('Restored supplementary requests.', flush=True)
        for key in sorted(target):
            print(key, admission_started(key), flush=True)


def terminate(signum, frame):
    raise SystemExit(128 + signum)


if __name__ == '__main__':
    signal.signal(signal.SIGTERM, terminate)
    main()
