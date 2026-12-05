"""Bind the directly rebuilt native SC175 cell to its released packed proof input."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

from continue_proofs_dec03 import t, w

repo = t.parent / 'mub6-fourier-sc175-20261204'
native = w / '.lake/mub6-upstream'
upstream = t.parent / 'mub6-intake-20261201/no-four'
lib = Path('KernelAtlas/X/SC175')
relative = lib / 'Subslabs/Cell00_09.lean'
geometry = native / 'kernel_atlas/lean'
pin = '827b48379bf52fc0272654afe54f682f7eb77036'
theorem = 'NoFourMUBs.KernelAtlas.X.SC175.sub2_0_9'
path = Path('kernel_atlas/lean') / lib / 'H2Slab00.lean'
published = subprocess.check_output(['git', '-C', upstream, 'show', f'{pin}:{path}'], text=True)
match = re.search(r'^noncomputable def hs_0_9 : List ℕ := unpackL (\d+) (\d+) (.+)$', published, re.M)
width, count = map(int, match.groups()[:2])
nums = re.findall(r'0x([0-9a-f]+)', match[3])
shape = re.sub(r'0x[0-9a-f]+', 'v', match[3])
assert shape == '(Nat.lor ' * (len(nums)-1) + '(v)' + ''.join(
    f' (Nat.shiftLeft v {i * 65536}))' for i in range(1, len(nums)))
packed = int(nums[-1] + ''.join(x.zfill(16384) for x in reversed(nums[:-1])), 16)
mask = (1 << width) - 1
words = [packed >> (i * width) & mask for i in range(count)]
assert packed >> (count * width) == 0
assert words == json.loads((t/'sc175-partitions/Cell00_09.json').read_bytes())['words']
assert match[0] in (geometry / lib / 'HintParts/Cell00_09/Base.lean').read_text()
assert 'theorem original : hs_0_9 = hints' in (geometry / lib / 'HintData/Cell00_09.lean').read_text()
statement = re.search(r'^theorem sub2_0_9 : (.*?) := by decide \+kernel$', published,re.M)[1]
source = geometry / relative
assert f'theorem sub2_0_9 : {statement} := by' in source.read_text()
obj = native / '.lake/build/lib/lean' / relative.with_suffix('.olean')
log = json.loads(obj.with_suffix('.trace').read_bytes())
assert not log['synthetic'] and any(f"'{theorem}' depends on axioms: [propext]" in i['message'] for i in log['log'])
source_hash, = [v for k,v in log['inputs'] if k == str(source.resolve())]
object_name, = log['outputs']['o']
cached = Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'/object_name
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
assert cached.samefile(obj) or sha(cached) == sha(obj)
closure = [source, geometry/lib/'HintData/Cell00_09.lean']
for part_dir in ['HintParts', 'PhysicalParts']:
    closure.extend(sorted((geometry/lib/part_dir/'Cell00_09').glob('*.lean')))
setup = json.loads((native/'.lake/build/ir'/relative.with_suffix('.setup.json')).read_bytes())['importArts']
actual = {}
for name in re.findall(r'^import ([\w.]+)$', source.read_text(), re.M):
    facets = setup[name]
    dep, = [native / f for facet in facets for f in facet if f.endswith('.olean')]
    actual[name] = sha(dep)
receipt = {'upstream': pin, 'lean_toolchain': 'leanprover/lean4:v4.35.0','theorem': theorem,
           'statement': statement, 'axioms': ['propext'], 'words': count, 'bits_per_word': width,
           'published_declaration_sha256': hashlib.sha256(match[0].encode()).hexdigest(),
           'source_sha256': sha(source), 'olean_sha256': sha(obj), 'lake_input': source_hash,
           'lake_output': object_name.split('.')[0],
           'source_files': {str(f.relative_to(geometry)): sha(f) for f in closure}, 'actual_imports': actual}
dest = repo/'pursuits/mub6/notes/sc175-cell00-09.json'
assert not dest.exists()
dest.write_text(json.dumps(receipt, indent=2)+'\n')
print(theorem,len(words),len(closure),receipt['olean_sha256'])
