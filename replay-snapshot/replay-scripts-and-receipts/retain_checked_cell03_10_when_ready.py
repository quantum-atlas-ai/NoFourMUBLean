"""Wait for the exact original 3,10 kernel object and verify its receipt."""
import json
from pathlib import Path
import time

from retain_sc175_pinned_cell import receipt, t

project = t / 'sc175-light-tail-replay'
key = 'sc175-isolated-tail-Cell03_10-4gib'
status = t / (key + '.exit')
log = t / (key + '.log')
while not (status.exists() and status.stat().st_mtime_ns >= log.stat().st_mtime_ns):
    time.sleep(20)
if status.read_text().strip() != '0':
    raise RuntimeError(f'{key} failed; see {log}')
result = receipt(project, project, 3, 10)
assert result['words'] == 18506
out = t / 'verified-pinned-sc175-cell03-10.json'
with out.open('x') as file:
    file.write(json.dumps(result, indent=2) + '\n')
