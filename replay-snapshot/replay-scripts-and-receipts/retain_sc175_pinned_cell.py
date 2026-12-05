"""Authenticate a named SC175 kernel result against the original packed hint declaration."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from continue_proofs_dec03 import t


UPSTREAM = t.parent / 'mub6-intake-20261201/no-four'
PIN = '827b48379bf52fc0272654afe54f682f7eb77036'
LIB = Path('KernelAtlas/X/SC175')
TOOLCHAIN = 'leanprover/lean4:v4.35.0'


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def receipt(project, root, i, j):
    name = f'Cell{i:02d}_{j:02d}'
    claim = f'sub2_{i}_{j}'
    symbolic_hint = f'hs_{i}_{j}'
    theorem = f'NoFourMUBs.KernelAtlas.X.SC175.{claim}'
    relative = LIB / 'Subslabs' / f'{name}.lean'
    source_path = Path('kernel_atlas/lean') / LIB / f'H2Slab{i:02d}.lean'
    original = subprocess.check_output(['git', '-C', UPSTREAM, 'show', f'{PIN}:{source_path}'], text=True)
    match = re.search(rf'^noncomputable def {symbolic_hint} : List ℕ := unpackL (\d+) (\d+) (.+)$', original, re.M)
    assert match is not None
    width, count = map(int, match.groups()[:2])
    nums = re.findall(r'0x([0-9a-f]+)', match[3])
    shape = re.sub(r'0x[0-9a-f]+', 'v', match[3])
    assert nums
    if len(nums) == 1:
        assert shape in ('v', '(v)')
    else:
        assert shape == '(Nat.lor ' * (len(nums)-1) + '(v)' + ''.join(
            f' (Nat.shiftLeft v {k * 65536}))' for k in range(1, len(nums)))
    packed = int(nums[-1] + ''.join(x.zfill(16384) for x in reversed(nums[:-1])), 16)
    mask = (1 << width) - 1
    expected = json.loads((t / 'sc175-partitions' / (name + '.json')).read_text())
    assert expected['cell'] == [i, j]
    assert [packed >> (k * width) & mask for k in range(count)] == expected['words']
    assert packed >> (count * width) == 0
    base = root / LIB / 'HintParts' / name / 'Base.lean'
    assert match[0] in base.read_text()
    hint_data = root / LIB / 'HintData' / f'{name}.lean'
    assert f'theorem original : {symbolic_hint} = hints' in hint_data.read_text()
    statement = re.search(rf'^theorem {claim} : (.*?) := by decide \+kernel$', original, re.M)[1]
    source = root / relative
    assert f'theorem {claim} : {statement} := by' in source.read_text()
    assert (project / 'lean-toolchain').read_text().strip() == TOOLCHAIN
    obj = project / '.lake/build/lib/lean' / relative.with_suffix('.olean')
    trace = json.loads(obj.with_suffix('.trace').read_bytes())
    assert not trace['synthetic']
    assert any(f"'{theorem}' depends on axioms: [propext]" in x['message'] for x in trace['log'])
    source_hash, = [v for k, v in trace['inputs'] if k == str(source.resolve())]
    object_name, = trace['outputs']['o']
    tool = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0'
    cached = tool / 'lake/cache/artifacts' / object_name
    assert cached.samefile(obj) or sha(cached) == sha(obj)
    closure = [source, hint_data]
    for part in ('HintParts', 'PhysicalParts'):
        closure.extend(sorted((root / LIB / part / name).glob('*.lean')))
    setup = json.loads((project / '.lake/build/ir' / relative.with_suffix('.setup.json')).read_bytes())['importArts']
    imports = {}
    for module in re.findall(r'^import ([\w.]+)$', source.read_text(), re.M):
        if module in setup:
            dependency, = [project / f for group in setup[module] for f in group if f.endswith('.olean')]
        else:
            assert module.startswith('Lean.'), module
            dependency = tool / 'lib/lean' / Path(*module.split('.')).with_suffix('.olean')
        imports[module] = sha(dependency)
    return {
        'upstream': PIN, 'lean_toolchain': TOOLCHAIN, 'theorem': theorem, 'statement': statement,
        'axioms': ['propext'], 'words': count, 'bits_per_word': width,
        'published_declaration_sha256': hashlib.sha256(match[0].encode()).hexdigest(),
        'source_sha256': sha(source), 'olean_sha256': sha(obj), 'lake_input': source_hash,
        'lake_output': object_name.split('.')[0], 'source_files': {str(f.relative_to(root)): sha(f) for f in closure},
        'actual_imports': imports,
    }


if __name__ == '__main__':
    project, source_root, dest = map(Path, sys.argv[1:4])
    row, column = map(int, sys.argv[4:])
    record = receipt(project, project / source_root, row, column)
    payload = json.dumps(record, indent=2) + '\n'
    if dest.exists():
        assert dest.read_text() == payload
    else:
        dest.write_text(payload)
    print(record['theorem'], record['words'], len(record['source_files']), record['olean_sha256'])
