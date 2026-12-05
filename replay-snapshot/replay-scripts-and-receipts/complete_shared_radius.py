"""Carry the real shared numerical modules through their original SC175 geometry and atlas consumers."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

from continue_proofs_dec03 import build, call, done, e, env, t, w

geometry = t / 'sc175-native-shared-geometry'
numbers = t / 'sc175-light-qa'
modules = Path('pursuits/mub6/formalization/joint')
joint_rel = Path('.lake/mub6-joint/work/package')
root = t.parent / 'mub6-shared-endpoint-20261203'


def wait_for(test):
    while not test():
        if any(done(key) for key in ('factored-global97', 'fourier97-global', 'sparse-global97')):
            sys.exit(0)
        time.sleep(30)


def source(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f'conflicting source or pinned manifest at {path}')
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def checked_output(project, name):
    obj = project / '.lake/build/lib/lean' / Path(*name.split('.')).with_suffix('.olean')
    trace = json.loads(obj.with_suffix('.trace').read_bytes())
    if trace['synthetic'] or not obj.stat().st_size:
        raise ValueError(f'missing native trace for {name}')
    return obj, trace


def expected_theorem(project, module, theorem):
    _, trace = checked_output(project, module)
    if not any(theorem + "' depends on axioms:" in s['message'] for s in trace['log']):
        raise ValueError(f'no audit output for {theorem}')


def prepare_joint():
    if not root.exists():
        sha = subprocess.check_output(['git', '-C', str(w), 'rev-parse', 'HEAD'], text=True).strip()
        subprocess.run(['git', '-C', str(w), 'worktree', 'add', '--detach', str(root), sha], check=True)
    assert (root / 'AGENTS.md').read_bytes() == (w / 'AGENTS.md').read_bytes()
    joint = root / joint_rel
    kit = w / modules
    for name in ('lean-toolchain', 'MUB6Joint.lean'):
        source(joint / name, (kit / name).read_bytes())
    for original in (kit / 'MUB6Joint').rglob('*.lean'):
        source(joint / original.relative_to(kit), original.read_bytes())
    mapped = os.path.relpath(geometry, joint)
    old = '../../../../.lake/mub6-upstream'
    config = (kit / 'lakefile.toml').read_text()
    assert config.count(old) == 1
    source(joint/'lakefile.toml', config.replace(old, mapped).encode())
    manifest = json.loads((kit / 'lake-manifest.json').read_bytes())
    pkgs = manifest['packages']
    native = next(x for x in pkgs if x['name'] == 'OQMUB6Replay')
    assert native['dir'] == old
    native['dir'] = mapped
    transitive = json.loads((geometry / 'lake-manifest.json').read_bytes())['packages']
    light = next(dict(x) for x in transitive if x['name'] == 'Mub6LightReplay')
    assert (geometry / light['dir']).resolve() == numbers.resolve()
    assert light['configFile'] == 'sc175-owned.toml' and all(x['name'] != light['name'] for x in pkgs)
    pkgs.append(dict(light, inherited=True, dir=os.path.relpath(numbers, joint)))
    source(joint/'lake-manifest.json', (json.dumps(manifest, indent=2)+'\n').encode())
    call('shared-radius-joint-prepare', [e,'prepare','--offline','--allow-local-heavy','--jobs','1',
         '--lean-threads','1','--memory-budget','6GiB','--local-pool-cpu','4','--local-pool-mib','24576'], joint)
    return joint


def main():
    wait_for(lambda: (t/'shared-geometry-source-binding.json').is_file())
    record = json.loads((t/'shared-geometry-source-binding.json').read_bytes())
    obj, _ = checked_output(numbers, record['module'])
    assert hashlib.sha256(obj.read_bytes()).hexdigest() == record['imported_object_sha256']
    build('shared-release-geometry', geometry,
          ['KernelAtlas.X.SC175.Sigma','KernelAtlas.X.SC175.ColorCertificate.Released','NoFourMUBs.X.Main'], 6)
    wait_for(lambda: (t/'sc175-light-all-done').exists())
    certs = json.loads((t/'sc175-light-cell-receipt.json').read_bytes())
    for a in range(12):
        for b in range(12):
            cell = f'Cell{a:02}_{b:02}'
            module = 'KernelAtlas.X.SC175.Subslabs.' + cell
            expected_theorem(numbers, module, f'NoFourMUBs.KernelAtlas.X.SC175.sub2_{a}_{b}')
            obj, _ = checked_output(numbers, module)
            assert certs[cell]['object_sha256'] == hashlib.sha256(obj.read_bytes()).hexdigest()
    build('shared-release-radius', geometry, ['NoFourMUBs.X.Radius0175'], 8)
    checked_output(geometry, 'NoFourMUBs.X.Radius0175')
    joint = prepare_joint()
    build('shared-group00', joint, ['MUB6Joint.Mixed.FourierGroup00'], 8)
    expected_theorem(joint, 'MUB6Joint.Mixed.FourierGroup00', 'MUB6Joint.MixedFourier.group00_excludes')
    scalars = root / 'QatlibOpenQuestions/OpenQuestions/MUB6/FourierSeedEnclosures'
    subprocess.run([sys.executable,'-B',root/'pursuits/mub6/experiments/export_fourier_seed_enclosures.py',scalars],
                   cwd=root,env=env,check=True)
    candidates = sorted((t/'generated-97-candidate').glob('*.lean'))
    assert len(candidates) == 26 and all((scalars/f.name).read_bytes()==f.read_bytes() for f in candidates)
    mixed = joint/'MUB6Joint/Mixed'
    source(mixed/'Fourier97.lean',(t/'Fourier97.lean').read_bytes())
    build('shared-all97',joint,['MUB6Joint.Mixed.Fourier97'],8)
    expected_theorem(joint, 'MUB6Joint.Mixed.Fourier97', 'MUB6Joint.MixedFourier.released_excludes')
    subprocess.run([sys.executable,'-B',root/'pursuits/mub6/experiments/export_fourier_chart_rows.py',mixed/'ChartRows'],
                   cwd=root,env=env,check=True)
    assert (mixed/'ChartRows/Group00.lean').read_bytes() == (w/modules/'MUB6Joint/Mixed/ChartRows/Group00.lean').read_bytes()
    source(mixed/'FourierCoverage.lean',(t/'FourierCoverage.lean').read_bytes())
    build('shared-global97',joint,['MUB6Joint.Mixed.FourierCoverage'],8)
    expected_theorem(joint, 'MUB6Joint.Mixed.FourierCoverage','MUB6Joint.MixedFourier.Released.greatest')


if __name__ == '__main__':
    main()
