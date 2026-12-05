"""Connect the independently audited first-ball and Tao certificates in one current-lock atlas."""
from hashlib import sha256
import json
from pathlib import Path
import re
from shutil import copy2
import time
import tomllib

from continue_proofs_dec03 import build, t

first = t / 'first-physical-using-shared-arithmetic/oq'
tao = t / 'tao-current-lock-oq'
overlay = t / 'first-seed-final-overlay'
pkg = Path('.lake/mub6-joint/work/package')
joint = first / pkg
release = '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
first_receipt = t / 'verified-complete-first-seed-closed-consumer.json'
tao_receipt = t / 'verified-tao-current-lock-global-consumer.json'
slot_key = 'first-original-atlas-slot-current-lock'
entry = 'MUB6Joint.Mixed.WithFirstAndTao'


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def read(p):
    return json.loads(p.read_bytes())


def module_path(name):
    return Path(*name.split('.')).with_suffix('.lean')


def obj(root, name):
    return root / '.lake/build/lib/lean' / module_path(name).with_suffix('.olean')


def admitted(key):
    marker, log = (t / (key + suffix) for suffix in ('.exit','.log'))
    return marker.exists() and log.exists() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns \
        and marker.read_text().strip() == '0'


def bind_sources():
    queue = [entry]
    copied = {}
    visited = {'MUB6Joint.CertifiedFirstSeed'}
    while queue:
        name = queue.pop()
        if name in visited:
            continue
        visited.add(name)
        relative = module_path(name)
        if name.startswith('MUB6Joint.'):
            source = (overlay if name == entry else tao / pkg) / relative
            dest = first / pkg / relative
        elif name.startswith('QatlibOpenQuestions.'):
            source, dest = tao / relative, first / relative
        else:
            continue
        if not source.is_file():
            assert dest.is_file(), name
            source = dest
        if dest.is_file():
            assert digest(dest) == digest(source), (name, dest, source)
        else:
            dest.parent.mkdir(exist_ok=True, parents=True)
            copy2(source, dest)
            copied[name] = digest(dest)
        queue.extend(re.findall(r'^(?:public |meta )?import ([\w.]+)', dest.read_text(), re.M))
    return copied, sorted(n for n in visited if n.startswith('MUB6Joint.'))


def extend_owned_modules(names):
    config = joint / 'lakefile.toml'
    text = config.read_text()
    libraries = tomllib.loads(text)['lean_lib']
    assert len(libraries) == 1 and libraries[0]['name'] == 'MUB6Joint'
    for attr in ('roots', 'globs'):
        old = libraries[0][attr]
        new = sorted(set(old) | set(names))
        text, n = re.subn(rf'^{attr} = \[[^\n]*\]$', f'{attr} = {json.dumps(new)}', text,
                          count=1, flags=re.M)
        assert n == 1
    config.write_text(text)


def shape():
    for directory in (joint, tao/pkg):
        version, = [d['rev'] for d in read(directory/'lake-manifest.json')['packages'] if d['name']=='Qatlib']
        assert version == release
    seed = read(first_receipt)
    assert seed['qatlib_revision'] == release
    assert digest(obj(joint, 'MUB6Joint.CertifiedFirstSeed')) == seed['consumer']['olean_sha256']
    tao_readback = read(tao_receipt)
    assert tao_readback['qatlib_revision'] == release
    return seed, tao_readback


def run():
    while not (first_receipt.is_file() and tao_receipt.is_file() and admitted(slot_key)):
        time.sleep(30)
    first_checked, tao_checked = shape()
    copied, names = bind_sources()
    extend_owned_modules(names)
    build('global-coverage-consumes-original-first-ball-and-tao', joint, [entry], 8)
    result = obj(joint, entry)
    src = joint / module_path(entry)
    trace = read(result.with_suffix('.trace'))
    assert not trace['synthetic'] and any(Path(p) == src for p, _ in trace['inputs'])
    theorems = ['MUB6Joint.MixedFourier.Pilot.certified_at_first',
                'MUB6Joint.MixedFourier.Pilot.greatest_with_first_and_tao']
    msg = re.sub(r'\s+', ' ', '\n'.join(x['message'] for x in trace['log']))
    for theorem in theorems:
        assert f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in msg
    setup = read(joint/'.lake/build/ir'/module_path(entry).with_suffix('.setup.json'))['importArts']
    inputs = {}
    for dep in ('MUB6Joint.CertifiedFirstSeed', 'MUB6Joint.Mixed.WithTaoCorrected'):
        artifact, = [joint/p for group in setup[dep] for p in group if p.endswith('.olean')]
        inputs[dep] = digest(artifact)
    assert inputs['MUB6Joint.CertifiedFirstSeed'] == first_checked['consumer']['olean_sha256']
    assert inputs['MUB6Joint.Mixed.WithTaoCorrected'] == digest(obj(tao/pkg, 'MUB6Joint.Mixed.WithTaoCorrected'))
    payload = {'qatlib_revision':release, 'theorems':theorems, 'source_sha256':digest(src), 'olean_sha256':digest(result),
               'copied_sources':copied, 'actual_imports':inputs, 'axioms':['propext','Classical.choice','Quot.sound']}
    (t/'verified-first-ball-and-tao-global-consumer.json').write_text(json.dumps(payload,indent=2)+'\n')


if __name__=='__main__':
    run()
