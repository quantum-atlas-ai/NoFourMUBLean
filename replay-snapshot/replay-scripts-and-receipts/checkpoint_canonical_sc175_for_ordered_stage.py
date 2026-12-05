"""Resume the original SC175 route after the first ordered physical integration check."""

from pathlib import Path
import hashlib
import json
import subprocess
import sys
import time

from continue_proofs_dec03 import build, done, env, t, w


KEY = 'fourier-source-group00-direct-exclusion'
SCOPE = 'qatlib-lean-build-1032574-3df2d511.scope'
OBJECT = 'KernelAtlas/X/SC175/PhysicalParts/Cell00_11/Part005'
NOTE = t / 'canonical-sc175-before-shared-edge-smoke.json'
CONTROL = ['systemctl', '--user']
LOWER = 'mub6-ordered-edges-to-four-real-source-exclusions.service'


def state(unit):
    return subprocess.check_output([*CONTROL, 'show', unit, '-p', 'ActiveState', '--value'],
                                   text=True, env=env).strip()


def terminal(key):
    log = t / (key + '.log')
    result = t / (key + '.exit')
    return result.is_file() and log.is_file() and result.stat().st_mtime_ns >= log.stat().st_mtime_ns


def checkpoint():
    log = t / (KEY + '.log')
    assert state(SCOPE) == 'active'
    description = subprocess.check_output([*CONTROL, 'show', SCOPE, '-p', 'Description', '--value'],
                                          text=True, env=env).strip()
    assert description.endswith('lake build MUB6Joint.Mixed.FourPlacedExclusion'), description
    assert f'Running as unit: {SCOPE}' in log.read_text()
    project = w / '.lake/mub6-upstream'
    obj = project / '.lake/build/lib/lean' / (OBJECT + '.olean')
    src = project / 'kernel_atlas/lean' / (OBJECT + '.lean')
    trace = json.loads(obj.with_suffix('.trace').read_bytes())
    assert not trace['synthetic'] and any(path == str(src) for path, _ in trace['inputs'])
    name, = trace['outputs']['o']
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    cache = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'
    assert digest(cache / name) == digest(obj)
    note = {'scope': SCOPE, 'target': 'MUB6Joint.Mixed.FourPlacedExclusion', 'last_checked_module': OBJECT,
            'checkpoint_source_sha256': digest(src), 'checkpoint_olean_sha256': digest(obj),
            'old_log_sha256': digest(log)}
    assert not NOTE.exists()
    NOTE.write_text(json.dumps(note, indent=2) + '\n')
    subprocess.run([*CONTROL, 'stop', SCOPE], check=True, env=env)
    assert state(SCOPE) == 'inactive'
    print('Preserved the checked original subproof and released its local build slot.', flush=True)


def resume():
    assert NOTE.is_file()
    while not terminal(KEY):
        time.sleep(10)
    if done(KEY) or done('fourier-four-source-upper-exclusions'):
        return
    while not terminal('sc175-ordered-stage-with-shared-arithmetic'):
        if terminal('sc175-upper-physical-ends') and not done('sc175-upper-physical-ends'):
            break
        if state(LOWER) in ('inactive', 'failed'):
            break
        time.sleep(30)
    project = w / '.lake/mub6-upstream'
    cell = 'KernelAtlas.X.SC175.Subslabs.Cell01_01'
    repair = 'sc175-canonical-bounded-cell01-01'
    build(repair, project, [cell], 8)
    from retain_sc175_pinned_cell import receipt
    data = receipt(project, project / 'kernel_atlas/lean', 1, 1)
    output = t / 'sc175-cell01-01-repaired-native.json'
    output.write_text(json.dumps(data, indent=2) + '\n')
    build(KEY, w / '.lake/mub6-joint/work/package', ['MUB6Joint.Mixed.FourPlacedExclusion'], 10)


if __name__ == '__main__':
    if '--checkpoint' in sys.argv:
        checkpoint()
    if '--resume' in sys.argv:
        resume()
