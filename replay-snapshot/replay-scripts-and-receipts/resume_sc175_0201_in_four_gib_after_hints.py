"""Release four GiB of the shared budget after the oversized hint checks have completed."""
import json
import os
from pathlib import Path
import subprocess
import time

from continue_proofs_dec03 import build, t
from replay_dense_sc175_tail import primary, receipt, run, secondary, sha256, tag

cell = 'Cell02_01'
audit_log = t / 'sc175-isolated-tail-Cell02_01-8gib.log'
status = t / 'sc175-isolated-tail-Cell02_01-8gib.exit'
kernel = secondary / '.lake/build/lib/lean/KernelAtlas/X/SC175/PhysicalParts' / cell
checked_part = kernel / 'Part001.olean'
owner = 4185836
unit = 'qatlib-lean-build-4185836-91f63946.scope'
runtime = dict(os.environ, XDG_RUNTIME_DIR='/run/user/1002',
               DBUS_SESSION_BUS_ADDRESS='unix:path=/run/user/1002/bus')


def already_exited():
    return status.is_file() and status.stat().st_mtime_ns >= audit_log.stat().st_mtime_ns


def already_recorded():
    records = secondary / 'verified-tail-receipts.json'
    return records.is_file() and cell in json.loads(records.read_bytes())


deadline = time.monotonic() + 420
while not (checked_part.exists() and checked_part.with_suffix('.trace').exists()
           and 'Built KernelAtlas.X.SC175.PhysicalParts.Cell02_01.Part001' in audit_log.read_text()):
    if already_exited() or time.monotonic() >= deadline:
        raise SystemExit('The existing 8 GiB replay finished or has not completed the intended checkpoint.')
    time.sleep(3)
trace = json.loads(checked_part.with_suffix('.trace').read_bytes())
assert not trace['synthetic']
proc = Path('/proc') / str(owner) / 'cmdline'
if already_recorded() or already_exited() or not proc.is_file():
    raise SystemExit('The checkpoint no longer belongs to a live 8 GiB replay.')
args = proc.read_bytes().split(b'\0')
assert b'qatlib-env' in Path(args[1].decode()).name.encode() and b'KernelAtlas.X.SC175.Subslabs.Cell02_01' in args
subprocess.run(['systemctl','--user','stop',unit],env=runtime,check=True)
print('Retained all packed hints and physical parts 0 and 1; resumed the same published proof at 4 GiB.',flush=True)
plan = json.loads((secondary/'exact-tail-source-plan.json').read_bytes())
try:
    build('sc175-isolated-tail-Cell02_01-at-four-after-cached-hints', secondary, [tag + '.' + cell], 4)
except RuntimeError:
    build('sc175-isolated-tail-Cell02_01-at-eight-after-cached-hints', secondary, [tag + '.' + cell], 8)
row, col = 2, 1
proof = receipt(secondary, secondary, row, col)
count, = [n for n, label in plan['cells'] if label == cell]
assert proof['words'] == count
for path, checksum in proof['source_files'].items():
    assert plan['sources'][path] == checksum == sha256((primary/path).read_bytes()).hexdigest()
store = secondary / 'verified-tail-receipts.json'
records = json.loads(store.read_bytes())
assert cell not in records
records[cell] = proof
temp = store.with_suffix('.resumed')
temp.write_text(json.dumps(records,indent=2)+'\n')
temp.replace(store)
run(plan['cells'], plan['sources'])
