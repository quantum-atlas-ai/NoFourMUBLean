"""Bind the tangent parameter check to the exact independently compiled scalar inputs."""
from hashlib import sha256
import json
from pathlib import Path
import re
import time

from continue_proofs_dec03 import t

numeric = t / 'sc175-light-qa'
geo = t / 'sc175-native-shared-geometry'
bases = [
    ('sc175-lightweight-kernel-original-parameter-inequalities', numeric,
     'KernelAtlas.SC175Replay.LiteralParams', 'AuditLiteral',
     ['scalar_bounds', 'nonnegative_bar', *[f'level{i}' for i in range(4)], *[f'col{i}' for i in range(4)]]),
    ('sc175-bind-light-parameter-inequalities-to-original-tangent', geo,
     'SC175Consumer.BoundLiteralParams', 'BoundLiteralParams', ['checked'])
]
prefix = 'NoFourMUBs.KernelAtlas.X.SC175.'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def status(key):
    mark, log = (t / (key + suffix) for suffix in ('.exit','.log'))
    if mark.is_file() and log.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns:
        return mark.read_text().strip()
    return None


def prove(key, project, module, namespace, names):
    while (result := status(key)) is None:
        time.sleep(30)
    if result != '0':
        raise RuntimeError(f'A verified output is unavailable for {key}.')
    rel = Path(*module.split('.'))
    src = project / rel.with_suffix('.lean')
    compiled = project / '.lake/build/lib/lean' / rel.with_suffix('.olean')
    trace = read(compiled.with_suffix('.trace'))
    assert not trace['synthetic'] and any(Path(path) == src for path,_ in trace['inputs'])
    axioms = {}
    log = '\n'.join(item['message'] for item in trace['log'])
    for suffix in names:
        theorem = prefix + namespace + '.' + suffix
        none = f"'{theorem}' does not depend on any axioms" in log
        found = re.search(re.escape(f"'{theorem}' depends on axioms:") + r'\s*\[([^\]]+)\]', log)
        if none:
            axioms[theorem] = []
        else:
            assert found, theorem
            used = set(re.findall(r'[\w.]+', found[1]))
            assert used <= allowed
            axioms[theorem] = sorted(used)
    return rel, src, compiled, {'source_sha256':digest(src),'olean_sha256':digest(compiled),'axioms':axioms}


def main():
    _, numeric_source, numeric_obj, numeric_record = prove(*bases[0])
    rational = (t / 'checks-sc175-literal-parameters-fraction.json')
    assert read(rational)['source_sha256'] == digest(numeric_source)
    defn, _, geo_obj, geometric_record = prove(*bases[1])
    setup = read(geo / '.lake/build/ir' / defn.with_suffix('.setup.json'))['importArts']
    imports = {}
    for name in ('KernelAtlas.SC175Replay.LiteralParams',
                 'KernelAtlas.X.SC175.T2Data', 'KernelAtlas.Tangent2S'):
        obj, = [geo / p for group in setup[name] for p in group if p.endswith('.olean')]
        imports[name] = digest(obj)
    assert imports['KernelAtlas.SC175Replay.LiteralParams'] == digest(numeric_obj)
    assert geo_obj.is_file()
    geometric_record['actual_imports'] = imports
    with (t / 'sc175-exact-tangent-parameter-kernel-binding.json').open('x') as f:
        json.dump({'lean_toolchain':(geo/'lean-toolchain').read_text().strip(),
                   'exact_rational_cross_check_sha256':digest(rational),
                   'arithmetic':numeric_record, 'geometry':geometric_record},f,indent=2)
        f.write('\n')


if __name__ == '__main__':
    main()
