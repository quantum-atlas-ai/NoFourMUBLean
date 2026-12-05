"""Give the original first-ball geometry the same numerical declarations as the checked slabs."""
from bisect import bisect_left
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib

from continue_proofs_dec03 import build, done, t, w

base = t / 'first-physical-using-shared-arithmetic'
root = base / 'oq'
geom = root / '.lake/mub6-upstream'
joint = root / '.lake/mub6-joint/work/package'
num = t / 'seed0-light-qa'
current = t.parent / 'mub6-fourier-sc175-20261204'
old_geom = w / '.lake/mub6-upstream'
old_joint = w / '.lake/mub6-joint/work/package'
lib = root / 'pursuits/mub6'
sys.path.insert(0, str(lib / 'experiments'))
sys.path.insert(0, str(lib / 'sources/no-four-mubs'))
from materialize import prepare
from project_sc175_arithmetic import GENERIC, declarations


def adjacent(source, target):
    return Path(os.path.relpath(target, source)).as_posix()


def add_dependency(project, name, source, extra=False):
    config = project / 'lakefile.toml'
    if not extra:
        config.write_text(config.read_text() + '\n[[require]]\nname = '
                          + json.dumps(name) + '\npath = ' + json.dumps(adjacent(project, source)) + '\n')
    manifest = project / 'lake-manifest.json'
    data = json.loads(manifest.read_bytes())
    if name in [pkg['name'] for pkg in data['packages']]:
        raise ValueError(f'duplicate lock entry for {name}')
    data['packages'].append({'type': 'path', 'name': name, 'scope': '',
                             'dir': adjacent(project, source), 'inherited': extra,
                             'configFile': 'lakefile.toml', 'manifestFile': 'lake-manifest.json'})
    manifest.write_text(json.dumps(data, indent=2) + '\n')


def share(path, owner, keys, imported):
    original = path.read_text()
    local_defs = declarations(original)
    positions = [0]
    lines = original.splitlines(keepends=True)
    for line in lines:
        positions.append(positions[-1] + len(line))
    removed = {}
    for key in keys:
        body = local_defs[key]
        if body != imported[key] or original.count(body) != 1:
            raise ValueError(f'declaration mismatch for {path}:{key}')
        pos = original.index(body)
        start = bisect_left(positions, pos)
        stop = bisect_left(positions, pos + len(body))
        if positions[start] != pos:
            raise ValueError(f'invalid declaration boundary for {key}')
        if start and lines[start - 1].rstrip().endswith('-/'):
            before = start - 1
            while before and not lines[before].startswith('/--'):
                if lines[before].startswith('/-!'):
                    break
                before -= 1
            if lines[before].startswith('/--'):
                start = before
        while start and lines[start - 1].startswith('set_option ') and lines[start - 1].rstrip().endswith(' in'):
            start -= 1
        for index in range(start, stop):
            if index in removed:
                raise ValueError(f'overlapping declaration boundaries for {key}')
            removed[index] = '\n' if index == start else ''
        binding[f'{path.relative_to(root)}:{key}'] = hashlib.sha256(body.encode()).hexdigest()
    split = next((i for i, line in enumerate(lines) if re.match(r'^(?:public )?import ', line)), 0)
    imports = 'public import ' if any(line.strip() == 'module' for line in lines[:split]) else 'import '
    path.write_text(''.join(removed.get(i, line) for i, line in enumerate(lines[:split]))
                    + imports + owner + '\n'
                    + ''.join(removed.get(i, lines[i]) for i in range(split, len(lines))))


def pinned_checkout(base_pkg, spec, roots):
    name, rev, url = (spec[key] for key in ('name', 'rev', 'url'))
    dest = base_pkg / name
    if dest.exists():
        if subprocess.check_output(['git', '-C', dest, 'rev-parse', 'HEAD'], text=True).strip() == rev:
            return
        raise FileExistsError(dest)
    for path in roots:
        src = path / name
        if src.is_dir() and subprocess.run(['git', '-C', src, 'cat-file', '-e', f'{rev}^{{commit}}'],
                                           stderr=subprocess.DEVNULL).returncode == 0:
            subprocess.run(['git', 'clone', '--local', '--quiet', '--no-checkout', src, dest], check=True)
            subprocess.run(['git', '-C', dest, 'remote', 'set-url', 'origin', url], check=True)
            subprocess.run(['git', '-C', dest, 'checkout', '--quiet', '--detach', rev], check=True)
            return
    raise ValueError(f'no exact local source for {name}@{rev}')


def configure():
    for folder in (geom.parent, joint.parent):
        folder.mkdir(parents=True, exist_ok=True)
    prepare(geom, joint=True)
    joint.mkdir()
    for item in sorted((lib / 'formalization/joint').glob('*')):
        if item.name == 'MUB6Joint':
            shutil.copytree(item, joint / item.name, ignore=shutil.ignore_patterns('Seed0Native'))
        if item.name in ('lakefile.toml', 'lean-toolchain'):
            shutil.copy2(item, joint / item.name)
    if not (joint / 'lean-toolchain').exists():
        shutil.copy2(root / 'lean-toolchain', joint / 'lean-toolchain')
    for name in ('HintSeedData.lean', 'HintNorm.lean'):
        file = joint / 'MUB6Joint' / name
        if not file.exists():
            shutil.copy2(old_joint / 'MUB6Joint' / name, file)
        elif file.read_bytes() != (old_joint / 'MUB6Joint' / name).read_bytes():
            raise ValueError(f'joint source mismatch for {name}')
    numeric = declarations((num / 'KernelAtlas/SC175Replay/Numerics.lean').read_text())
    for key, names in GENERIC.items():
        share(geom / 'kernel_atlas/lean/KernelAtlas' / (key + '.lean'), 'KernelAtlas.SC175Replay.Numerics',
              names.split(), numeric)
    oq = root / 'QatlibOpenQuestions/OpenQuestions/MUB6'
    label_declarations = declarations((num / 'MUB6Joint/FirstArithmetic/Labels.lean').read_text())
    for name, keys in {'StageCLabelPair': 'PhaseLabel', 'Seed0PhaseLabels': 'rawLabels label',
                       'StageCTerminalLabels': 'digit', 'StageCRefinedLabels': 'offsets defect accepts',
                       'StageCRefinedTree': 'Ticks Tree slot', 'Seed0RefinedCover': 'test block branch catalog',
                       'Seed0HintOwner': 'same tagged'}.items():
        share(oq / (name + '.lean'), 'MUB6Joint.FirstArithmetic.Labels', keys.split(), label_declarations)
    arithmetic_defs = declarations((num / 'MUB6Joint/FirstArithmetic/Data.lean').read_text())
    seed_keys = [key for key in arithmetic_defs if key == 'cfg' or re.fullmatch(r'T[1-5]_\d+|L[1-5]', key)]
    if len(seed_keys) != 66:
        raise ValueError('unexpected published root list')
    share(joint / 'MUB6Joint/HintSeedData.lean', 'MUB6Joint.FirstArithmetic.Data', seed_keys, arithmetic_defs)
    share(joint / 'MUB6Joint/HintTangentData.lean', 'MUB6Joint.FirstArithmetic.Data', ('tcfg2', 't2cfg'), arithmetic_defs)
    imported = declarations((num / 'MUB6Joint/FirstArithmetic/Owners.lean').read_text())
    share(joint / 'MUB6Joint/HintOwners.lean', 'MUB6Joint.FirstArithmetic.Owners', ('ticks', 'hinted'), imported)
    expected = sum(len(names.split()) for names in GENERIC.values()) + 16 + 66 + 2 + 2
    if len(binding) != expected:
        raise ValueError(f'unexpected number of shared declarations: {len(binding)}, expected {expected}')
    packages = []
    for variant in (root, geom):
        add_dependency(variant, 'Mub6FirstTreeArithmetic', num)
        for spec in json.loads((variant / 'lake-manifest.json').read_bytes())['packages']:
            if spec['type'] != 'git':
                continue
            earlier = next((item for item in packages if item['name'] == spec['name']), None)
            if earlier is not None:
                if earlier['rev'] != spec['rev']:
                    raise ValueError(f'conflicting pin for {spec["name"]}')
            else:
                packages.append(dict(spec, inherited=True))
    manifest = joint / 'lake-manifest.json'
    manifest.write_text(json.dumps({'version': '1.3.0', 'packagesDir': '.lake/packages',
                                    'packages': packages, 'name': 'MUB6JointCheck', 'lakeDir': '.lake'}, indent=2) + '\n')
    add_dependency(joint, 'QatlibOpenQuestions', root, extra=True)
    add_dependency(joint, 'OQMUB6Replay', geom, extra=True)
    add_dependency(joint, 'Mub6FirstTreeArithmetic', num, extra=True)
    for project in (root, geom, joint):
        spec = json.loads((project / 'lake-manifest.json').read_bytes())
        package_dir = project / '.lake/packages'
        package_dir.mkdir(parents=True, exist_ok=True)
        roots = [(candidate / '.lake/packages') for candidate in (current, old_geom, old_joint, num)]
        jobs = [pkg for pkg in spec['packages'] if pkg['type'] == 'git']
        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(lambda pkg: pinned_checkout(package_dir, pkg, roots), jobs))
    print('Exact shared declarations:', len(binding), flush=True)
    (base / 'shared-declarations.json').write_text(json.dumps(binding, indent=2, sort_keys=True) + '\n')
    (joint / 'MUB6Joint/SharedFirstSlab.lean').write_text('''import MUB6Joint.HintCover
import MUB6Joint.Seed0Native.Slab02_03
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

/-- Continuous first-seed coverage using the already checked integer proof on the original roots 2 and 3. -/
theorem shared_slab (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - T1_2.k/192| ≤ 2^3/192)
    (h2 : |β m2 - T2_3.k/192| ≤ 2^3/192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    ∃ (u : I6 → ℝ) (a : ℝ), u j0 = 0 ∧ 0 ≤ a ∧ (∀ j, |β j-u j| ≤ a) ∧
      ((∀ δ, Admissible (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ →
        LeafRej ((1/(2*Real.pi)) • Pmat tab.pq) δ u a) ∨ HintOwners.Labelled u a) :=
  HintCover.closed_sub _ _ (by simp [L1]) (by simp [L2]) _ Seed0Native.Slab02_03.checked β h0 h1 h2 cube

#print axioms shared_slab
run_cmd do
  for ax in ← Lean.collectAxioms ``shared_slab do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint
''')
    original = (t / 'snapshot/joint/MUB6Joint/CertifiedFirstSeed.lean').read_text()
    if original.count('Seed0Native.all_checks') != 2:
        raise ValueError('unexpected first-ball adapter')
    closed = original.replace('import MUB6Joint.Seed0Native.Whole', 'import MUB6Joint.FirstArithmetic.Whole')
    closed = closed.replace('import MUB6Joint.FirstBallChecks', 'import MUB6Joint.FirstBallChecks')
    closed = closed.replace('Seed0Native.all_checks', 'Seed0Native.integer_checks')
    (joint / 'MUB6Joint/CertifiedFirstSeed.lean').write_text(closed)


binding = {}
if __name__ == '__main__':
    if '--configure' in sys.argv:
        configure()
    if '--check' in sys.argv:
        assert (base / 'shared-declarations.json').is_file()
        build('first-verified-numeric-slab-in-continuous-geometry', joint, ['MUB6Joint.SharedFirstSlab'], 6)
        import time
        while not done('first-light-original-all144'):
            time.sleep(30)
        build('first-seed-from-shared-arithmetic-and-complete-physical-graph', joint,
              ['MUB6Joint.CertifiedFirstSeed'], 10)
