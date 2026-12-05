"""Check the fixed 2346 closed ball and its atlas consumer on the current public lock."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from continue_proofs_dec03 import build, strict, t

current = t.parent / 'mub6-fourier-sc175-20261204'
geometry = t / 'group00-geometry-qa'
target = t / 'tao-current-lock-oq'
joint_dir = Path('.lake/mub6-joint/work/package')
old = strict / joint_dir
joint = target / joint_dir
archive = current / 'pursuits/mub6/formalization/joint'
revision = '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
gate = 'group00-original-2346-global-atlas-consumer-kernel'
entry = 'MUB6Joint.PilotBox.CertifiedMatched2346'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def path_of(name):
    return Path(*name.split('.')).with_suffix('.lean')


def check_lock():
    for project in (current, target, joint):
        ver, = [p['rev'] for p in read(project / 'lake-manifest.json')['packages'] if p['name'] == 'Qatlib']
        assert ver == revision, project
    actual = subprocess.check_output(['git', '-C', joint / '.lake/packages/Qatlib', 'rev-parse', 'HEAD'],
                                     text=True).strip()
    assert actual == revision


def collect():
    planned = {}
    pending = [entry]
    while pending:
        name = pending.pop()
        path = path_of(name)
        if name in planned:
            continue
        if name.startswith('MUB6Joint.'):
            dest = joint / path
            sources = [old / path, geometry / path, archive / path]
        else:
            assert name.startswith('QatlibOpenQuestions.')
            dest = target / path
            sources = [current / path, strict / path, geometry / path]
        found = [src for src in sources if src.is_file()]
        if not found:
            if not dest.exists():
                raise FileNotFoundError(path)
            found = [dest]
        source = found[0]
        if dest.exists() and digest(dest) != digest(source):
            raise RuntimeError(f'Current-lock source differs from the intended verified declaration: {path}')
        planned[name] = source, dest
        pending.extend(n for n in re.findall(r'^(?:public |meta )?import ([\w.]+)', source.read_text(), re.M)
                       if n.startswith(('QatlibOpenQuestions.', 'MUB6Joint.')))
    return planned


def wait_gate():
    result, log = (t / (gate + suffix) for suffix in ('.exit', '.log'))
    while not (result.is_file() and log.is_file() and result.stat().st_mtime_ns >= log.stat().st_mtime_ns
               and result.read_text().strip() == '0'):
        time.sleep(30)


def collect_and_check():
    check_lock()
    planned = collect()
    print('Exact source modules for the current lock:', len(planned), flush=True)
    if '--inspect' in sys.argv:
        return
    for module, (source, _) in planned.items():
        if module.startswith('MUB6Joint.'):
            assert source == old / path_of(module), module
    for source, dest in planned.values():
        if not dest.exists():
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copy2(source, dest)
        assert digest(dest) == digest(source)
    build('group00-original-2346-ball-and-atlas-current-lock', joint, [entry], 8)
    records = {}
    for module, theorems in [
        ('MUB6Joint.PilotBox.CertifiedActual2346', ['original']),
        (entry, ['matched', 'excludes', 'atlas_uses_original']),
    ]:
        path = path_of(module)
        source = joint / path
        obj = joint / '.lake/build/lib/lean' / path.with_suffix('.olean')
        trace = read(obj.with_suffix('.trace'))
        assert not trace['synthetic'] and any(Path(f) == source for f, _ in trace['inputs'])
        msg = re.sub(r'\s+', ' ', '\n'.join(item['message'] for item in trace['log']))
        for theorem in theorems:
            assert f"'{module}.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in msg
        imports = read(joint / '.lake/build/ir' / path.with_suffix('.setup.json'))['importArts']
        verified_inputs = {}
        for dep in re.findall(r'^import (MUB6Joint\.[\w.]+)$', source.read_text(), re.M):
            actual, = [joint / f for group in imports[dep] for f in group if f.endswith('.olean')]
            assert actual.resolve() == (joint / '.lake/build/lib/lean' /
                                       path_of(dep).with_suffix('.olean')).resolve()
            verified_inputs[dep] = digest(actual)
        records[module] = {'theorems': theorems, 'source_sha256': digest(source), 'olean_sha256': digest(obj),
                           'imports': verified_inputs}
    receipt = {'qatlib_revision': revision, 'lean_toolchain': (joint/'lean-toolchain').read_text().strip(),
               'axioms': ['propext', 'Classical.choice', 'Quot.sound'], 'records': records}
    with (t/'verified-group00-original-2346-ball-current-lock.json').open('x') as fp:
        fp.write(json.dumps(receipt, indent=2) + '\n')


if __name__ == '__main__':
    if '--inspect' not in sys.argv:
        wait_gate()
    collect_and_check()
