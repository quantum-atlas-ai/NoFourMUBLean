"""Retry only a failed exact cubic arithmetic build using independent kernel rows."""
import json
from hashlib import sha256
from pathlib import Path
import time

from assemble_actual_sc175_upper_join import put
from continue_proofs_dec03 import build, t
from prepare_split_cubic_binding_dec05 import base, module, name, out, work

key = 'group00-2346-real-cubic-predictor-interval-kernel'
mark, log = (t/(key+suffix) for suffix in ('.exit','.log'))

while not (mark.is_file() and log.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    time.sleep(30)
if mark.read_text().strip()=='0':
    raise SystemExit(0)
# Record the exact source that failed before substituting the same arithmetic in separate rows.
report=json.loads((out/'source-bindings.json').read_bytes())
root=base/(name+'.lean')
current=work/root
original=current.read_bytes()
assert sha256(original).hexdigest()==report['original_source_sha256']
put(out/'direct-source-before-row-retry.lean',original)
for name,digest in report['sources'].items():
    path=Path(name)
    if path==root:
        continue
    payload=(out/path).read_bytes()
    assert sha256(payload).hexdigest()==digest
    put(work/path,payload)
payload=(out/root).read_bytes()
assert sha256(payload).hexdigest()==report['sources'][root.as_posix()]
pending=current.with_suffix('.lean.row-retry')
pending.write_bytes(payload)
pending.replace(current)
build(key,work,[module],8)
