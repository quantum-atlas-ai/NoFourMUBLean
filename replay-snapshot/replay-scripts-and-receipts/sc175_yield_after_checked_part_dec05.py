"""Give the explicit Stage C composition one slot at the next verified SC175 checkpoint."""

import json
import os
import re
import signal
import subprocess
from pathlib import Path
from time import monotonic, sleep

from continue_proofs_dec03 import build, env, t


primary = t / 'sc175-light-qa'
objects = primary / '.lake/build/lib/lean/KernelAtlas/X/SC175'
original_log = t / 'sc175-light-cells-Cell02_07.log'
stage_log = t / 'sc175-stage-from-finite-index-transport.log'
stage_file = t / 'sc175-stage-from-finite-index-transport.exit'
numeric_module = 'KernelAtlas.X.SC175.Subslabs.'
checkpoint = objects / 'PhysicalParts/Cell03_04/Part006.olean'
runner = 3649902
lease = 748486


def admitted():
    return 'Running as unit: qatlib-lean-build-' in stage_log.read_text()


def alive(pid):
    return Path(f'/proc/{pid}').is_dir()


def ready():
    trace = checkpoint.with_suffix('.trace')
    return checkpoint.is_file() and trace.is_file() and not json.loads(trace.read_bytes())['synthetic']


def verified(cell):
    obj = objects/'Subslabs'/(cell+'.olean')
    trace = obj.with_suffix('.trace')
    if not obj.is_file() or not trace.is_file():
        return False
    event=json.loads(trace.read_bytes())
    a,b=map(int,cell[4:].split('_'))
    return not event['synthetic'] and any(
        f"sub2_{a}_{b}' depends on axioms: [propext]" in log['message'] for log in event['log'])


def resume():
    rows = []
    for source in (t/'sc175-partitions').glob('Cell*.json'):
        count = len(json.loads(source.read_bytes())['words'])
        rows.append((count,source.stem))
    assert len(rows)==144
    pending = [name for _,name in sorted(rows) if not verified(name)]
    for i in range(0,len(pending),6):
        batch = [cell for cell in pending[i:i+6] if not verified(cell)]
        if batch:
            targets = [numeric_module+cell for cell in batch]
            build('sc175-light-resumed-after-stage-'+batch[0],primary,targets)
    assert all(verified(cell) for _,cell in rows)
    (t/'sc175-light-all-done').write_text('144\n')


def yield_slot():
    deadline = monotonic()+360
    while alive(runner) and alive(lease) and not admitted() and monotonic()<deadline:
        if ready():
            break
        sleep(2)
    if not ready() or admitted() or not alive(runner) or not alive(lease):
        print('The original numerical run continues with its existing process.',flush=True)
        return
    assert Path(f'/proc/{lease}/fd/1').resolve() == original_log.resolve()
    assert b'/verify_light_sc_cells.py\x00' in Path(f'/proc/{runner}/cmdline').read_bytes()
    scope = re.search(r'^Running as unit: (qatlib-lean-build-748486-[a-f0-9]+\.scope)', original_log.read_text(),re.M)[1]
    fd = os.pidfd_open(runner)
    stopped = False
    yielded = False
    try:
        signal.pidfd_send_signal(fd,signal.SIGSTOP)
        stopped = True
        subprocess.run(['systemctl','--user','stop',scope],env=env,check=True)
        yielded = True
        signal.pidfd_send_signal(fd,signal.SIGTERM)
        print('Saved the exact numerical checkpoint before yielding to Stage C:',checkpoint,flush=True)
    finally:
        if stopped:
            try:
                signal.pidfd_send_signal(fd,signal.SIGCONT)
            except ProcessLookupError:
                pass
        os.close(fd)
    if yielded:
        wait = monotonic()+90
        while not admitted() and alive(905763) and monotonic()<wait:
            if stage_file.is_file() and stage_file.stat().st_mtime_ns>=stage_log.stat().st_mtime_ns:
                break
            sleep(2)
        resume()


if __name__ == '__main__':
    yield_slot()
