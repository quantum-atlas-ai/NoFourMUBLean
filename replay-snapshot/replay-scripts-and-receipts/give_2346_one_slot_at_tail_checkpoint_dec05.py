"""Retain the dense SC175 shard before lending its shared-pool slot to the 2346 cubic proof."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic, sleep

from continue_proofs_dec03 import env, t
from replay_dense_sc175_tail import run, secondary

key = 'sc175-isolated-tail-Cell04_05-4gib'
tail_log = t/(key+'.log')
tail_status = tail_log.with_suffix('.exit')
part = Path('KernelAtlas/X/SC175/PhysicalParts/Cell04_05/Part000.lean')
artifact = secondary/'.lake/build/lib/lean'/part.with_suffix('.olean')
trace = artifact.with_suffix('.trace')
tail_unit = 'qatlib-lean-build-897248-7a1390a4.scope'
run_unit = 'mub6-resume-0201-at-four-gib-after-checked-hints-and-physical-parts.service'
test = 'group00-2346-first-cubic-physical-channel'
next_test = 'group00-2346-first-cubic-projected-row'
target_unit = 'mub6-verify-original-2346-cubic-coefficients-before-and-after-projection.service'


def control(*args):
    return subprocess.run(['systemctl','--user',*args],env=env,text=True,capture_output=True)


def active(unit):
    return control('is-active','--quiet',unit).returncode==0


def terminal(name):
    log, mark = (t/(name+suffix) for suffix in ('.log','.exit'))
    return (mark.read_text().strip() if mark.is_file() and log.is_file()
            and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns else None)


def admitted(name):
    log = t/(name+'.log')
    return log.is_file() and 'Running as unit: qatlib-lean-build-' in log.read_text()


def shard():
    if not artifact.is_file() or not trace.is_file():
        return None
    event=json.loads(trace.read_bytes())
    if event['synthetic'] or not any(Path(f)==secondary/part for f,_ in event['inputs']):
        return None
    return sha256(artifact.read_bytes()).hexdigest()


def run_until_admitted(name, seconds):
    deadline = monotonic()+seconds
    prefer = subprocess.Popen([sys.executable,'-Bu',t/'prioritize_original_fourier_stage_dec05.py',name],
                              env=env)
    try:
        while prefer.poll() is None and not admitted(name) and not terminal(name) and monotonic()<deadline:
            sleep(4)
    finally:
        if prefer.poll() is None:
            prefer.terminate()
        prefer.wait(timeout=30)


def main():
    deadline=monotonic()+420
    while not shard() and active(tail_unit) and monotonic()<deadline:
        if terminal(test) or admitted(test) or not active(target_unit):
            return
        sleep(5)
    digest=shard()
    if not digest or not active(tail_unit) or not active(target_unit) or terminal(test) or admitted(test):
        return
    assert Path('/proc/897248/fd/1').resolve()==tail_log.resolve()
    assert f'Running as unit: {tail_unit}' in tail_log.read_text()
    assert tail_status.exists() is False or tail_status.stat().st_mtime_ns<tail_log.stat().st_mtime_ns

    prefer=subprocess.Popen([sys.executable,'-Bu',t/'prioritize_original_fourier_stage_dec05.py',test],env=env)
    try:
        sleep(5)
        if not active(tail_unit) or not active(target_unit) or admitted(test):
            return
        stop=control('stop',tail_unit)
        assert stop.returncode==0,stop.stderr
        print('Retained the exact physical SC175 checkpoint',str(artifact),digest,flush=True)
    finally:
        if prefer.poll() is None:
            deadline=monotonic()+90
            while prefer.poll() is None and not admitted(test) and not terminal(test) and monotonic()<deadline:
                sleep(4)
            if prefer.poll() is None:
                prefer.terminate()
        prefer.wait(timeout=30)
    if active(tail_unit):
        return
    deadline=monotonic()+180
    while active(run_unit) and monotonic()<deadline:
        sleep(4)
    assert not active(run_unit), 'The previous tail scheduler still owns the original target.'
    if admitted(test):
        deadline=monotonic()+360
        while terminal(test) is None and active(target_unit) and monotonic()<deadline:
            sleep(8)
        if terminal(test)=='0' and active(target_unit):
            run_until_admitted(next_test,60)
    assert shard()==digest
    frozen=json.loads((secondary/'exact-tail-source-plan.json').read_bytes())
    run(frozen['cells'],frozen['sources'])


if __name__=='__main__':
    main()
