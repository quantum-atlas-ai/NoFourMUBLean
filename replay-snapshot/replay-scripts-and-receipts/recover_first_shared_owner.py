"""Give the actual arithmetic modules a single Lake owner in the joint first-ball build."""
from pathlib import Path
import json
import time

from continue_proofs_dec03 import build, done, t

s = t / 'first-physical-using-shared-arithmetic' / 'oq'
g = s / '.lake/mub6-upstream'
p = s / '.lake/mub6-joint/work/package'
q = t / 'seed0-light-qa'
failed = 'first-verified-numeric-slab-in-continuous-geometry'
receipt = t / (failed + '.exit')
log = t / (failed + '.log')
while not receipt.is_file() or receipt.stat().st_mtime_ns < log.stat().st_mtime_ns:
    time.sleep(15)
if done(failed):
    raise SystemExit('The first shared ownership check has already passed.')
details = log.read_text()
assert 'Running MUB6Joint.FirstArithmetic.Owners' in details and 'error: no such file or directory' in details
assert 'Running KernelAtlas.SC175Replay.Numerics' in details


def scope_module(config, name, prefixes):
    """Restrict a Lean library's ownership to the exact listed modules."""
    marker = f'[[lean_lib]]\nname = "{name}"'
    prefix, key, remainder = config.partition(marker)
    if not key:
        raise ValueError(f'cannot find lean library {name}')
    section, delim, after = remainder.partition('\n[[')
    location = '' if not delim else delim + after
    assert 'roots =' not in section and 'globs =' not in section
    return prefix + key + section.rstrip() + '\nroots = ' + json.dumps(prefixes) + '\n' + location


def scope_exact(project, lib, scope_root, where):
    modules = sorted('.'.join(f.relative_to(scope_root).with_suffix('').parts) for f in where.rglob('*.lean'))
    file = project / 'lakefile.toml'
    raw = file.read_text()
    scoped = scope_module(raw, lib, modules)
    key = 'roots = ' + json.dumps(modules) + '\n'
    assert scoped.count(key) == 1
    file.write_text(scoped.replace(key, key + 'globs = ' + json.dumps(modules) + '\n'))


scope_exact(g, 'KernelAtlas', g / 'kernel_atlas/lean', g / 'kernel_atlas/lean/KernelAtlas')
scope_exact(p, 'MUB6Joint', p, p / 'MUB6Joint')
cfg = (q / 'lakefile.toml').read_text()
for own, roots in [('KernelAtlas', ['KernelAtlas.SC175Replay']),
                   ('MUB6Joint', ['MUB6Joint.FirstArithmetic', 'MUB6Joint.Seed0Native'])]:
    cfg = scope_module(cfg, own, roots)
    key = 'roots = ' + json.dumps(roots) + '\n'
    cfg = cfg.replace(key, key + 'globs = ' + json.dumps([prefix + '.*' for prefix in roots]) + '\n')
owned = q / 'first-owned.toml'
if owned.exists():
    assert owned.read_text() == cfg
else:
    owned.write_text(cfg)
for project in (s, g, p):
    file = project / 'lake-manifest.json'
    manifest = json.loads(file.read_bytes())
    dependency, = [pkg for pkg in manifest['packages'] if pkg['name'] == 'Mub6FirstTreeArithmetic']
    dependency['configFile'] = owned.name
    file.write_text(json.dumps(manifest, indent=2) + '\n')

build('first-shared-object-with-disjoint-lake-owners', p, ['MUB6Joint.SharedFirstSlab'], 6)
setup = json.loads((p / '.lake/build/ir/MUB6Joint/SharedFirstSlab.setup.json').read_bytes())['importArts']
actual, = [p / file for group in setup['MUB6Joint.Seed0Native.Slab02_03'] for file in group
            if file.endswith('.olean')]
import hashlib
expected = json.loads((s.parent / 'slab-input-binding.json').read_bytes())
assert hashlib.sha256(actual.read_bytes()).hexdigest() == expected['olean_sha256']
print('The first-ball continuous consumer imported the existing audited original Slab02_03 object.', flush=True)
while not done('first-light-original-all144'):
    time.sleep(30)
build('first-seed-from-shared-arithmetic-and-complete-physical-graph', p, ['MUB6Joint.CertifiedFirstSeed'], 10)
