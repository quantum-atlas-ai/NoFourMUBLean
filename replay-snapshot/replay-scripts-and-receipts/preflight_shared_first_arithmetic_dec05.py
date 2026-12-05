"""Give the first-ball arithmetic and SC175 a single common numerical module."""

from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from time import sleep

from continue_proofs_dec03 import build, t


first = t / 'seed0-light-qa'
shared = t / 'sc175-light-qa'
combined = t / 'mub6-combined-first-arithmetic'
numerical = Path('KernelAtlas/SC175Replay/Numerics')
sample = 'MUB6Joint.Seed0Native.Slab02_03'
key = 'first-slab-with-original-shared-sc175-core'


def sha(file):
    return sha256(file.read_bytes()).hexdigest()


def read(file):
    return json.loads(file.read_bytes())


def send(path, body):
    if path.exists():
        assert path.read_bytes() == body, path
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('xb') as handle:
            handle.write(body)


def stage():
    assert sha(first/numerical.with_suffix('.lean')) == sha(shared/numerical.with_suffix('.lean'))
    assert (first/'lean-toolchain').read_bytes() == (shared/'lean-toolchain').read_bytes()
    current = (first/'first-owned.toml').read_text()
    old = '''[[lean_lib]]
name = "KernelAtlas"
roots = ["KernelAtlas.SC175Replay"]
globs = ["KernelAtlas.SC175Replay.*"]
'''
    new = '''[[require]]
name = "Mub6LightReplay"
path = "../sc175-light-qa"
'''
    assert current.count(old) == 1
    send(combined/'lakefile.toml', current.replace(old,new).encode())
    manifest = read(first/'lake-manifest.json')
    assert not any(p['name']=='Mub6LightReplay' for p in manifest['packages'])
    manifest['packages'].append(dict(type='path', scope='', name='Mub6LightReplay', manifestFile='lake-manifest.json',
                                     inherited=False, dir='../sc175-light-qa', configFile='lakefile.toml'))
    send(combined/'lake-manifest.json', (json.dumps(manifest,indent=2)+'\n').encode())
    send(combined/'lean-toolchain',(first/'lean-toolchain').read_bytes())
    exact = {}
    for root in ('FirstArithmetic','Seed0Native'):
        for path in sorted((first/'MUB6Joint'/root).rglob('*.lean')):
            body = path.read_bytes()
            assert set(re.findall(rb'^import (KernelAtlas\.[\w.]+)$', body,re.M)) <= {b'KernelAtlas.SC175Replay.Numerics'}
            relative = path.relative_to(first)
            send(combined/relative,body)
            exact[str(relative)] = sha(path)
    # The previous inventory also included the now-shared numerical source.
    assert len(exact)+1==659 and len(list((combined/'MUB6Joint/Seed0Native').glob('Slab*.lean')))==144
    send(combined/'source-bindings.json',(json.dumps(exact,indent=2)+'\n').encode())
    print('Bound',len(exact),'first-ball sources to the current SC175 numerical owner.',flush=True)


def audit():
    path = Path(*sample.split('.'))
    setup = read(combined/'.lake/build/ir'/path.with_suffix('.setup.json'))
    module = 'KernelAtlas.SC175Replay.Numerics'
    [actual] = [combined / p for group in setup['importArts'][module] for p in group if p.endswith('.olean')]
    expected = sha(shared/'.lake/build/lib/lean'/numerical.with_suffix('.olean'))
    assert sha(actual)==expected
    obj = combined/'.lake/build/lib/lean'/path.with_suffix('.olean')
    trace = read(obj.with_suffix('.trace'))
    [name] = [p for p in trace['outputs']['o'] if p.endswith('.olean')]
    cache = Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'
    result = {'module':sample,'module_olean_sha256':sha(cache/name),
              'common_sc175_numerics':expected,'source_bindings_sha256':sha(combined/'source-bindings.json')}
    receipt = read(t/'first-physical-using-shared-arithmetic/slab-input-binding.json')
    assert receipt['olean_sha256']==result['module_olean_sha256']
    send(t/'first-slab-single-numerical-owner.json',(json.dumps(result,indent=2)+'\n').encode())
    print('Read back the same audited first-slab object.',flush=True)


if __name__=='__main__':
    stage()
    if sys.argv[1:]==['--run']:
        gate=t/'sc175-stage-from-finite-index-transport.exit'
        log=gate.with_suffix('.log')
        while not (gate.is_file() and gate.stat().st_mtime_ns>=log.stat().st_mtime_ns):
            sleep(20)
        build(key,combined,[sample],6)
        audit()
