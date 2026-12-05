"""Save the original (0,11) window when its own audited object is ready."""
import json
from pathlib import Path
import subprocess
import time

from continue_proofs_dec03 import env, t, w
from retain_sc175_pinned_cell import receipt

project = w / '.lake/mub6-upstream'
obj = project / '.lake/build/lib/lean/KernelAtlas/X/SC175/Subslabs/Cell00_11.olean'
trace = obj.with_suffix('.trace')
scope = 'qatlib-lean-build-386992-38fda2c1.scope'
theorem = 'NoFourMUBs.KernelAtlas.X.SC175.sub2_0_11'
while True:
    if obj.is_file() and trace.is_file():
        proof = json.loads(trace.read_bytes())
        if not proof['synthetic'] and any(f"'{theorem}' depends on axioms: [propext]" in log['message'] for log in proof['log']):
            break
    state = subprocess.check_output(['systemctl', '--user', 'show', scope, '-p', 'ActiveState', '--value'],
                                    env=env, text=True).strip()
    if state not in ('active', 'activating', 'deactivating'):
        raise SystemExit(f'{scope} is {state} without an audited {theorem} object')
    time.sleep(20)

record = receipt(project, project / 'kernel_atlas/lean', 0, 11)
out = t / 'sc175-cell00-11-native-on-bounded-build.json'
body = json.dumps(record, indent=2) + '\n'
if out.exists():
    assert out.read_text() == body
else:
    with out.open('x') as file:
        file.write(body)
print(theorem, record['words'], record['olean_sha256'], flush=True)
