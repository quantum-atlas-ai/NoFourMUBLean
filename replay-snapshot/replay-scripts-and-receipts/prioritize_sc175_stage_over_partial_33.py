"""Let the four-ball Stage construction claim the slot held by the supplemental window group."""
from pathlib import Path
import hashlib
import json
import subprocess
import time

from continue_proofs_dec03 import build, done, env, t

KEY = 'sc175-ordered-stage-with-shared-arithmetic'
WINDOWS = 'shared-33-geometry-at-original-radii'
SCOPE = 'qatlib-lean-build-2029682-3e734c39.scope'
PROJECT = t / 'sc175-native-shared-geometry'
CONTROL = ['systemctl', '--user']


def read_scope(key):
    return subprocess.check_output([*CONTROL, 'show', SCOPE, '-p', key, '--value'],
                                   text=True, env=env).strip()


def stage_ready_or_active():
    log = t / (KEY + '.log')
    if not log.is_file():
        return False, False
    lines = log.read_text().splitlines()
    admitted = any(line.startswith('Running as unit:') for line in lines)
    for line in lines:
        if line.startswith('LOCAL_ADMISSION '):
            data = json.loads(line.split(' ', 1)[1])
            if data.get('targets') == ['KernelAtlas.X.SC175.UpperPairs.Stage']:
                return data.get('estimated_peak_mib') == 6144, admitted
    return False, admitted


while not done(WINDOWS):
    can_run, launched = stage_ready_or_active()
    if launched or read_scope('ActiveState') != 'active':
        raise SystemExit(0)
    if can_run:
        break
    time.sleep(10)
else:
    raise SystemExit(0)

assert read_scope('Description').endswith('lake build SC175Consumer.Windows33AtBars')
assert 'Running as unit: ' + SCOPE in (t / (WINDOWS + '.log')).read_text()
root = PROJECT / '.lake/build/lib/lean/SC175Consumer'
saved = {}
for name in ('Windows33', 'PublishedOperator'):
    obj = root / (name + '.olean')
    assert not json.loads(obj.with_suffix('.trace').read_bytes())['synthetic']
    saved[name] = hashlib.sha256(obj.read_bytes()).hexdigest()
if (root / 'Windows33AtBars.olean').is_file():
    raise SystemExit(0)
cg = Path('/sys/fs/cgroup' + read_scope('ControlGroup'))
counters = {key: int(value) for key, value in (line.split() for line in (cg / 'memory.events').read_text().splitlines())}
assert counters['max'] >= 8000
if stage_ready_or_active()[1]:
    raise SystemExit(0)
subprocess.run([*CONTROL, 'stop', SCOPE], env=env, check=True)
evidence = {'released': SCOPE, 'memory_events': counters, 'preserved_dependencies': saved,
            'priority': 'KernelAtlas.X.SC175.UpperPairs.Stage'}
(t / 'sc175-partial-33-slot-returned.json').write_text(json.dumps(evidence, indent=2) + '\n')
print('Released the supplemental slot with both original proof objects preserved.', flush=True)
while not done(KEY):
    time.sleep(20)
build(WINDOWS, PROJECT, ['SC175Consumer.Windows33AtBars'], 6)
