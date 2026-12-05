"""Connect the lightweight root and edge replays to the four original enclosures."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
import tomllib

from continue_proofs_dec03 import build, done, t, w
from prepare_sc175_shared_edge_geometry import render
from replay_sc175_upper_pairs import confirm_shared_core


BASE = t / 'sc175-native-shared-geometry'
UPPER = t / 'sc175-upper-geometry'
GEO = t / 'sc175-upper-shared-geometry'
NUMBERS = t / 'sc175-light-qa'
EDGES = t / 'sc175-pure-edge-arithmetic'
OLD_JOINT = w / '.lake/mub6-joint/work/package'
OLD_GEO = w / '.lake/mub6-upstream'
ARITH_GEOMETRY = t / 'sc175-arithmetic-edge-replay/kernel_atlas/lean/KernelAtlas'
JOIN = t / 'sc175-upper-join-sources'
COMPLETE = t / 'sc175-all-continuous-cover-inputs-v2'
NEW = t.parent / 'mub6-fourier-sc175-20261204'
JOINT = t / 'sc175-upper-four-source-joint'
CANONICAL = 'fourier-source-group00-direct-exclusion'
SHARED_GEOMETRY = Path('kernel_atlas/lean/KernelAtlas')
UPPER_PATH = Path('X/SC175/UpperPairs')
ROWS = 'sc175-original-upper-all'
ROOTS = 'sc175-all-original-root-pairs-light'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, path
    else:
        path.write_bytes(data)


def package_manifest(directory):
    return json.loads((directory / 'lake-manifest.json').read_bytes())


def requirement(name, root, location, *, inherited=False, config='lakefile.toml'):
    return {'type': 'path', 'name': name, 'scope': '', 'dir': os.path.relpath(location, root),
            'inherited': inherited, 'configFile': config, 'manifestFile': 'lake-manifest.json'}


def copy_git_deps(root, packages, available):
    """Install exactly the pinned source checkouts for an independent Lake workspace."""
    location = root / '.lake/packages'
    location.mkdir(parents=True, exist_ok=True)

    def clone(dep):
        name, rev, url = (dep[k] for k in ('name', 'rev', 'url'))
        dst = location / name
        if not dst.exists():
            candidates = [p / '.lake/packages' / name for p in available]
            src = next(p for p in candidates if p.exists()
                       and subprocess.run(['git', '-C', p, 'cat-file', '-e', rev + '^{commit}'],
                                          stderr=subprocess.DEVNULL).returncode == 0)
            subprocess.run(['git', 'clone', '--local', '--quiet', '--no-checkout', src, dst], check=True)
            subprocess.run(['git', '-C', dst, 'remote', 'set-url', 'origin', url], check=True)
            subprocess.run(['git', '-C', dst, '-c', 'core.hooksPath=/dev/null',
                            'checkout', '--quiet', '--detach', rev], check=True)
        actual = subprocess.check_output(['git', '-C', dst, 'rev-parse', 'HEAD'], text=True).strip()
        assert actual == rev, (name, actual, rev)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(clone, (p for p in packages if p['type'] == 'git')))


def bring_direct_tube(root):
    """Bring only the extra declared imports needed by the audited original placement."""
    search_roots = (Path('kernel_atlas/lean'), Path('lean'), Path('lean/Step1Gen/lean'))
    needed = ['KernelAtlas.X.SC175.DirectTube']
    visited = set()
    added = set()
    while needed:
        name = needed.pop()
        if name in visited or not name.startswith(('KernelAtlas.', 'NoFourMUBs.', 'Step1.')):
            continue
        visited.add(name)
        relative = Path(*name.split('.')).with_suffix('.lean')
        src = next((OLD_GEO / r / relative for r in search_roots if (OLD_GEO / r / relative).is_file()), None)
        if src is None:
            continue
        dst = root / src.relative_to(OLD_GEO)
        if not dst.exists():
            put(dst, src.read_bytes())
            added.add(name)
        needed.extend(re.findall(r'^import ([\w.]+)$', dst.read_text(), re.M))
    return added


def configure_geometry():
    if (GEO / 'shared-source-receipt.json').exists():
        return
    GEO.mkdir()
    for folder in ('kernel_atlas', 'lean', 'SC175Consumer'):
        shutil.copytree(BASE / folder, GEO / folder)
    put(GEO / 'lean-toolchain', (BASE / 'lean-toolchain').read_bytes())
    additions = bring_direct_tube(GEO)
    target = GEO / SHARED_GEOMETRY
    overlay = render()
    # These checkers are declared by the two numerical dependency packages.
    except_owned = {'Joint2K', 'X/SC175/RowValues'}
    names = {'KernelAtlas.' + name.replace('/', '.') for name in except_owned}
    for module in except_owned:
        candidate = target / (module + '.lean')
        if module == 'X/SC175/RowValues':
            assert candidate.read_bytes() == (EDGES / 'KernelAtlas' / (module + '.lean')).read_bytes()
        moved = GEO / 'retained-source' / (module + '.lean')
        moved.parent.mkdir(exist_ok=True, parents=True)
        candidate.rename(moved)
    replacements = ['Bins', 'Tables', 'Tangent', 'Tangent2K', 'X/SC175/Data', 'X/SC175/T2Data',
                    'EdgeCheckData', 'Joint2S']
    edits = {}
    for module in replacements:
        path = target / (module + '.lean')
        path.write_text(overlay[module])
        edits[module] = sha(path.read_bytes())
    for name in ('Edges', 'StageCK'):
        path = target / (name + '.lean')
        raw = (ARITH_GEOMETRY / (name + '.lean')).read_bytes()
        path.write_bytes(raw)
        edits[name] = sha(raw)
    for name in ('Stage', 'PairSymmetry'):
        path = UPPER_PATH / (name + '.lean')
        source = (UPPER / (name + '.lean')).read_bytes()
        if name == 'PairSymmetry':
            assert source == (NEW / 'pursuits/mub6/sources/no-four-mubs/sc175/PairSymmetry.lean').read_bytes()
        put(target / path, source)
        edits[path.as_posix()] = sha(source)

    config = (BASE / 'lakefile.toml').read_text()
    parsed = tomllib.loads(config)
    lib, = [x for x in parsed['lean_lib'] if x['name'] == 'KernelAtlasGeometry']
    additions.update('KernelAtlas.' + m.replace('/', '.') for m in ('EdgeCheckData',
                     'X/SC175/UpperPairs.PairSymmetry', 'X/SC175/UpperPairs.Stage'))
    for field in ('roots', 'globs'):
        current = lib[field]
        proposed = sorted((set(current) - names) | {m for m in additions if m.startswith('KernelAtlas.')})
        config, n = re.subn(rf'^{field} = \[[^\n]*\]$', field + ' = ' + json.dumps(proposed),
                            config, count=1, flags=re.M)
        assert n == 1
    config += '\n[[require]]\nname = "Mub6Sc175EdgesArithmetic"\npath = "../sc175-pure-edge-arithmetic"\n'
    put(GEO / 'lakefile.toml', config.encode())
    manifest = package_manifest(BASE)
    used, = [dep for dep in manifest['packages'] if dep['name'] == 'Mub6LightReplay']
    used['configFile'] = 'sc175-shared-core.toml'
    manifest['packages'].append(requirement('Mub6Sc175EdgesArithmetic', GEO, EDGES))
    put(GEO / 'lake-manifest.json', (json.dumps(manifest, indent=2) + '\n').encode())
    put(GEO / 'shared-source-receipt.json', (json.dumps(edits, indent=2, sort_keys=True) + '\n').encode())
    print('Prepared the continuous geometry with disjoint arithmetic owners.', flush=True)


def configure_joint(checkout=True):
    root_imports = ['QatlibOpenQuestions', 'OQMUB6Replay']
    config = 'name = "MUB6JointSc175Upper"\n\n[leanOptions]\nautoImplicit = false\n'
    config += '\n[[lean_lib]]\nname = "MUB6Joint"\n'
    packages = {}
    for name, checkout in zip(root_imports, (NEW, GEO)):
        config += f'\n[[require]]\nname = "{name}"\npath = "{os.path.relpath(checkout, JOINT)}"\n'
        for dep in package_manifest(checkout)['packages']:
            item = dict(dep, inherited=True)
            if item['type'] == 'path':
                item['dir'] = os.path.relpath(checkout / item['dir'], JOINT)
            key = item['name']
            if key in packages:
                fields = ('type', 'url', 'rev', 'configFile', 'manifestFile', 'dir')
                assert all(item.get(f) == packages[key].get(f) for f in fields), (item, packages[key])
            else:
                packages[key] = item
        packages[name] = requirement(name, JOINT, checkout)
    manifest = {'version': '1.3.0', 'packagesDir': '.lake/packages', 'packages': list(packages.values()),
                'name': 'MUB6JointSc175Upper', 'lakeDir': '.lake'}
    put(JOINT / 'lakefile.toml', config.encode())
    put(JOINT / 'lean-toolchain', (NEW / 'lean-toolchain').read_bytes())
    put(JOINT / 'lake-manifest.json', (json.dumps(manifest, indent=2) + '\n').encode())
    folder = Path('MUB6Joint/Mixed')
    for f in ('FourierGroup00Bounds', 'SourceTube', 'FourPlaced'):
        name = folder / (f + '.lean')
        put(JOINT / name, (OLD_JOINT / name).read_bytes())
    closure = folder / 'FourPlacedExclusion.lean'
    put(JOINT / closure, (JOIN / closure).read_bytes())
    if checkout:
        copy_git_deps(JOINT, manifest['packages'], (NEW, BASE, OLD_JOINT))


def wait_for(*names):
    while not all(done(n) for n in names):
        if done(CANONICAL):
            raise SystemExit('The original route already certified all four seed enclosures.')
        time.sleep(30)


def run():
    wait_for('sc175-upper-physical-ends')
    confirm_shared_core()
    manifest = package_manifest(GEO)
    copy_git_deps(GEO, manifest['packages'], (BASE, EDGES, OLD_GEO))
    key = 'sc175-ordered-stage-with-shared-arithmetic'
    target = ['KernelAtlas.X.SC175.UpperPairs.Stage']
    for memory in (6, 8, 10):
        try:
            build(key, GEO, target, memory)
        except RuntimeError:
            report = (t / (key + '.log')).read_text().lower()
            exhausted = any(word in report for word in
                            ('memory_exception', 'oom-kill', 'out of memory', 'excessive memory consumption'))
            if memory == 10 or not exhausted:
                raise
        else:
            break
    wait_for(ROWS, ROOTS)
    put(GEO / 'SC175Consumer/AllAtBars.lean', (COMPLETE / 'AllAtBars.lean').read_bytes())
    put(GEO / 'SC175Consumer/StageUpper.lean', (JOIN / 'SC175Consumer/StageUpper.lean').read_bytes())
    build('sc175-complete-stage-with-upper-pairs', GEO, ['SC175Consumer.StageUpper'], 10)
    configure_joint()
    build('fourier-four-source-upper-exclusions', JOINT, ['MUB6Joint.Mixed.FourPlacedExclusion'], 10)


if __name__ == '__main__':
    configure_geometry()
    if '--check-joint-sources' in sys.argv:
        configure_joint(checkout=False)
    if '--run' in sys.argv:
        run()
