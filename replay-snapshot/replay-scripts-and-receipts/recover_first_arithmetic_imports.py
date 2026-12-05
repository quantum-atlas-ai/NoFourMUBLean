"""Repair verified first-ball arithmetic imports in the isolated geometry build."""

from functools import cache
import hashlib
import json
from pathlib import Path
import re
import sys
import time

from continue_proofs_dec03 import build, done, t


oq = t / 'first-physical-using-shared-arithmetic/oq'
joint = oq / '.lake/mub6-joint/work/package'
geometry = oq / '.lake/mub6-upstream'
numeric = t / 'seed0-light-qa'
failed = 'first-shared-object-with-disjoint-lake-owners'
receipt = t / (failed + '.exit')
log = t / (failed + '.log')
shared_labels = 'MUB6Joint.FirstArithmetic.Labels'
target = 'MUB6Joint.SharedFirstSlab'
IMPORT = re.compile(r'^(?:(?:public|private|meta) )?import ([\w.]+)\s*$', re.M)


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


@cache
def source(module):
    path = Path(*module.split('.')).with_suffix('.lean')
    if module.startswith('QatlibOpenQuestions.'):
        roots = (oq,)
    elif module.startswith('MUB6Joint.'):
        roots = (joint, numeric)
    elif module.startswith(('KernelAtlas.', 'NoFourMUBs.', 'Hadamard6.')):
        roots = (geometry / 'kernel_atlas/lean', geometry / 'lean', numeric)
    else:
        return None
    found = [base / path for base in roots if (base / path).is_file()]
    if len(found) > 1:
        raise ValueError(f'more than one declaration owner for {module}: {found}')
    return found[0] if found else None


legacy = {}


@cache
def transitively_requires_legacy(module):
    if module == shared_labels:
        return True
    path = source(module)
    if path is None:
        return False
    text = path.read_text()
    dependencies = [transitively_requires_legacy(dep) for dep in IMPORT.findall(text)]
    if any(dependencies) and text.startswith('module\n'):
        assert path.is_relative_to(oq / 'QatlibOpenQuestions/OpenQuestions/MUB6')
        legacy[path] = text
        return True
    return False


transitively_requires_legacy(target)
assert any(f.name == 'StageCTerminalLabels.lean' for f in legacy)
print('Isolated first-ball modules requiring legacy imports:',
      ', '.join(p.stem for p in sorted(legacy)), flush=True)

if '--run' not in sys.argv:
    raise SystemExit(0)

while not receipt.is_file() or receipt.stat().st_mtime_ns < log.stat().st_mtime_ns:
    time.sleep(15)
if done(failed):
    raise SystemExit('The first shared-object geometry build already passed.')
assert 'cannot import non-`module` ' + shared_labels + ' from `module`' in log.read_text()

report = {}
for path, before in legacy.items():
    body = before.removeprefix('module\n\n')
    body = re.sub(r'^public (import )', r'\1', body, flags=re.M)
    body = body.replace('@[expose] public section\n', '')
    assert not re.search(r'^(?:module$|public |private import |@\[expose\])', body, re.M)
    assert IMPORT.findall(before) == IMPORT.findall(body)
    report[str(path.relative_to(oq))] = {'before_sha256': sha(path)}
    path.write_text(body)
    report[str(path.relative_to(oq))]['after_sha256'] = sha(path)

(oq.parent / 'legacy-first-consumer-imports.json').write_text(json.dumps(report, indent=2) + '\n')
expected = json.loads((oq.parent / 'slab-input-binding.json').read_text())
independent = numeric / '.lake/build/lib/lean/MUB6Joint/Seed0Native/Slab02_03.olean'
assert sha(independent) == expected['olean_sha256']
build('first-shared-object-with-original-legacy-imports', joint, [target], 10)
setup_file = joint / '.lake/build/ir/MUB6Joint/SharedFirstSlab.setup.json'
setup = json.loads(setup_file.read_bytes())['importArts']
actual, = [joint / file for group in setup['MUB6Joint.Seed0Native.Slab02_03']
           for file in group if file.endswith('.olean')]
assert sha(actual) == sha(independent) == expected['olean_sha256']
print('The continuous theorem consumed the exact original Slab02_03 object.', flush=True)
