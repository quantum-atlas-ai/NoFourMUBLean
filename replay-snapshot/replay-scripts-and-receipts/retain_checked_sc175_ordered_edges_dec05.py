"""Preserve the exact edge witnesses consumed by the original SC175 Stage C."""

from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from continue_proofs_dec03 import t


edges = t / 'sc175-pure-edge-arithmetic'
stage = t / 'sc175-upper-shared-geometry'
numeric = t / 'sc175-light-qa'
upstream = t.parent / 'mub6-intake-20261201/no-four'
cache = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'
pin = '827b48379bf52fc0272654afe54f682f7eb77036'
family = 'KernelAtlas.X.SC175.UpperPairs'
ns = 'NoFourMUBs.KernelAtlas.X.SC175.UpperPairs'
white = {'Classical.choice', 'Quot.sound', 'propext'}
archive = t.parent / 'mub6-fourier-sc175-20261204/pursuits/mub6'


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def path(name):
    return Path(*name.split('.'))


def source(project, name):
    file = path(name).with_suffix('.lean')
    return project / ('kernel_atlas/lean' if project == stage and name.startswith('KernelAtlas.') else '.') / file


def read(path):
    return json.loads(path.read_bytes())


def audit(project, name, theorem=None):
    src = source(project, name)
    trace = project / '.lake/build/lib/lean' / path(name).with_suffix('.trace')
    proof = read(trace)
    assert not proof['synthetic'] and any(item == str(src) for item, _ in proof['inputs'])
    [object_file] = proof['outputs']['o']
    obj = cache / object_file
    local = trace.with_suffix('.olean')
    assert local.exists() and sha(local) == sha(obj), name
    data = {'source_sha256': sha(src), 'olean_sha256': sha(obj), 'trace_sha256': sha(trace)}
    if theorem:
        log = '\n'.join(item['message'] for item in proof['log'])
        match = re.search(re.escape(f"'{theorem}' depends on axioms:") + r'\s*\[([^\]]+)\]', log)
        assert match and set(re.findall(r'[\w.]+', match[1])) == white
        data.update(theorem=theorem, axioms=sorted(white))
    return data


def consumed(project, module, dependency):
    setup = read(project / '.lake/build/ir' / path(module).with_suffix('.setup.json'))
    [artifact] = [project / f for group in setup['importArts'][dependency] for f in group
                  if f.endswith('.olean')]
    return sha(artifact)


def originals():
    inputs = t / 'sc175-pair-hints'
    data = read(inputs / 'source.json')
    assert data['upstream'] == pin
    raw = subprocess.check_output(['git', '-C', upstream, 'show',
                                   pin + ':kernel_atlas/lean/KernelAtlas/X/SC175/Hints2.lean'])
    assert sha256(raw).hexdigest() == data['source_sha256']
    cells = {}
    for name, table in data['tables'].items():
        file = inputs / (name + '.json')
        assert sha(file) == table['sparse_sha256']
        hints = read(file)
        assert len(hints) == 408
        total = sum(j >= i for i, row in enumerate(hints) for j, _ in row)
        assert total == table['nonzero'] - table['lower_triangle_nonzero']
        cells[name] = dict(ascending_hints=total, sparse_sha256=table['sparse_sha256'])
    return {'source_sha256': data['source_sha256'], 'hint_tables': cells}


def ordered_rows():
    all_rows = family + '.Rows.All'
    data = audit(edges, all_rows, ns + '.edges_checked')
    blocks = {}
    checked = 0
    for first in range(0, 408, 24):
        block = f'{family}.Rows.Block{first:03}'
        cert = audit(edges, block)
        assert consumed(edges, all_rows, block) == cert['olean_sha256']
        sha_rows = sha256()
        block_checks = 0
        for i in range(first, first + 24):
            row = f'{family}.Rows.Row{i:03}'
            attested = audit(edges, row)
            assert consumed(edges, block, row) == attested['olean_sha256']
            body = source(edges, row).read_text()
            terms = re.findall(r'^private theorem window(\d+) : allNat (\d+) \(fun d => '
                               r'checkPair (\d+) orth unbiased \((\d+) \+ \((\d+) \+ d\)\)\) = true :=',
                               body, re.M)
            ranges = [(start, min(16, 408 - i - start), i, i, start) for start in range(0, 408 - i, 16)]
            assert [tuple(map(int, term)) for term in terms] == ranges
            assert f'theorem checked : Rows {i} {i + 1} :=' in body
            block_checks += sum(length for _, length, *_ in ranges)
            sha_rows.update(f"{row} {attested['source_sha256']} {attested['olean_sha256']}\n".encode())
        checked += block_checks
        blocks[f'{first:03}'] = dict(cert, rows=[first, first + 24], physical_tests=block_checks,
                                    source_and_olean_list_sha256=sha_rows.hexdigest())
    assert checked == 408 * 409 // 2
    data.update(physical_tests=checked, blocks=blocks)
    return data


def assemble():
    ord_rows = family + '.OrderedRows'
    generic = family + '.Stage'
    edges_stat = ordered_rows()
    generic_stat = audit(stage, generic, ns + '.stage_from_ordered')
    ordered = audit(edges, ord_rows, ns + '.ordered_of_rows')
    arithmetic = 'KernelAtlas.SC175Replay.Numerics'
    published = 'KernelAtlas.SC175Replay.Data'
    baseline = numeric / '.lake/build/lib/lean'
    numbers = sha(baseline / path(arithmetic).with_suffix('.olean'))
    captured = sha(baseline / path(published).with_suffix('.olean'))
    assert consumed(edges, ord_rows, arithmetic) == consumed(stage, generic, arithmetic) == numbers
    assert consumed(edges, ord_rows, published) == consumed(stage, 'KernelAtlas.X.SC175.L2Data', published) == captured
    ordered['shared_numeric_imports'] = {arithmetic: numbers, published: captured}
    generic_stat['shared_numeric_imports'] = {arithmetic: numbers}
    return {'source_commit': pin, 'lean_toolchain': 'leanprover/lean4:v4.35.0',
            'published_input': originals(), 'ordered_rows': edges_stat,
            'ordered_row_eliminator': ordered, 'geometric_assembly': generic_stat}


if __name__ == '__main__':
    report = assemble()
    path = t / 'sc175-ordered-physical-pairs-and-stage.json'
    path.write_text(json.dumps(report, indent=2) + '\n')
    print(report['ordered_rows']['physical_tests'], 'exact ascending label pairs', flush=True)
