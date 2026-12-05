"""Consume the five newly checked physical windows at the released SC175 radii."""
import hashlib
import json
import re
from pathlib import Path

from continue_proofs_dec03 import build, t

numbers = t / 'sc175-light-qa'
geometry = t / 'sc175-native-shared-geometry'
root = t.parent / 'mub6-fourier-sc175-20261204'
targets = [(1, 9), (4, 2), (7, 9), (10, 2), (11, 5)]
receipts = json.loads((root / 'pursuits/mub6/notes/sc175-segmented-physical-cells.json').read_bytes())['cells']
relative = Path('KernelAtlas/X/SC175/Subslabs')
key = 'NextFive'


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def put(path, content):
    if path.exists() and path.read_text() != content:
        raise ValueError(f'conflicting source at {path}')
    path.write_text(content)


names = [f'Cell{i:02d}_{j:02d}' for i, j in targets]
for name in names:
    f = numbers / relative / (name + '.lean')
    obj = numbers / '.lake/build/lib/lean' / relative / (name + '.olean')
    assert sha(f) == receipts[name]['source_sha256']
    assert sha(obj) == receipts[name]['olean_sha256']
    assert not json.loads(obj.with_suffix('.trace').read_bytes())['synthetic']

path = numbers / 'KernelAtlas/SC175Replay/Windows33.lean'
text = path.read_text()
start = text.index('import Lean.Util.CollectAxioms')
imports = 'import KernelAtlas.SC175Replay.Window\n' + ''.join(
    'import KernelAtlas.X.SC175.Subslabs.' + name + '\n' for name in names)
text = imports + text[start:].replace('Windows33', key)
a = text.index('  [⟨')
b = text.index('\n\n', a)
entries = [f'⟨⟨{i}, by change {i} < 12; decide⟩, ⟨{j}, by change {j} < 12; decide⟩, ⟨hs_{i}_{j}, sub2_{i}_{j}⟩⟩'
           for i, j in targets]
text = text[:a] + '  [' + ',\n   '.join(entries) + ']' + text[b:]
text = text.replace('windows.length = 33', f'windows.length = {len(entries)}')
text = re.sub(r'(?<=w.second.val\)\) =\n)    \[[^\n]+\] := rfl',
              '    [' + ', '.join(f'({i},{j})' for i, j in targets) + '] := rfl', text)
assert '[(1,9), (4,2), (7,9), (10,2), (11,5)] := rfl' in text
put(path.with_name(key + '.lean'), text)
for template in ('Windows33', 'Windows33AtBars'):
    src = geometry / 'SC175Consumer' / (template + '.lean')
    put(src.with_name(template.replace('Windows33', key) + '.lean'), src.read_text().replace('Windows33', key))

build('sc175-next-five-in-original-continuous-geometry', geometry, ['SC175Consumer.NextFiveAtBars'], 8)
from bind_five_continuous_sc175_objects import check_bindings

check_bindings(t, root)
