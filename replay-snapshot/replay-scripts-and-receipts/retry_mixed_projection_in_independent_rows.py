"""Lower the peak memory of the mixed projection without changing its checks."""
import re
import subprocess
import sys
import time

from continue_proofs_dec03 import done, t

project = t / 'group00-geometry-qa'
pilot = project / 'MUB6Joint/PilotBox'
module = 'SplitMixedProjectionLiteral2346'
name = f'MUB6Joint.PilotBox.{module}'
key = 'group00-2346-split-exact-mixed-projection'
root = pilot / (module + '.lean')
saved = t / (module + '.whole.lean')


def sharded_projection():
    if not saved.exists():
        saved.write_bytes(root.read_bytes())
    original = saved.read_text()
    start = original.index('private theorem row00')
    stop = original.index('private theorem checked_rows')
    entries = list(re.finditer(r'private theorem (row\d+) : rowOK (\d+) = true := by\n  decide \+kernel', original[start:stop]))
    assert [int(m[2]) for m in entries] == list(range(21))
    setup = 'set_option autoImplicit false\nset_option warningAsError true\nset_option maxHeartbeats 0\nset_option maxRecDepth 30000'
    common = original[:start].replace('private def rowOK', '/-- Whether every column meets both interval identities. -/\ndef rowOK')
    (pilot / (module + 'Data.lean')).write_text(common.rstrip() + f'\n\nend {name}\n')
    imports = []
    for i in range(0, len(entries), 3):
        shard = f'{module}Rows{i//3:02}'
        imports.append(f'import MUB6Joint.PilotBox.{shard}')
        lines = [f'import {name}Data', '', setup, '', f'namespace {name}', '']
        for entry in entries[i:i+3]:
            lines.append(f'/-- Exact center and radius checks for mixed-projection row {entry[2]}. -/')
            lines.append(entry[0].replace('private theorem ', 'theorem '))
            lines.append('')
        lines.extend([f'end {name}', ''])
        path = pilot / (shard + '.lean')
        path.write_text('\n'.join(lines))
    root.write_text('\n'.join(imports) + f'\nimport Lean.Util.CollectAxioms\n\n{setup}\n\nnamespace {name}\n\n' + original[stop:])


mark = t / (key + '.exit')
log = t / (key + '.log')
while not mark.is_file() or mark.stat().st_mtime_ns < log.stat().st_mtime_ns:
    time.sleep(10)
if not done(key):
    sharded_projection()
    subprocess.run([sys.executable, '-B', 'verify_group00_split_projection_and_mass.py'],
                   cwd=t, check=True)

