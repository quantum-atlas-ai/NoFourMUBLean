"""Verify that the continuous proof consumes the audited physical objects."""
import hashlib
import json
from pathlib import Path
import re
import time

from continue_proofs_dec03 import t


def check_bindings(workspace, repo):
    numbers = workspace / 'sc175-light-qa'
    geometry = workspace / 'sc175-native-shared-geometry'
    inputs = json.loads((repo / 'pursuits/mub6/notes/sc175-segmented-physical-cells.json').read_bytes())['cells']
    names = ['Cell01_09', 'Cell04_02', 'Cell07_09', 'Cell10_02', 'Cell11_05']

    def object_path(project, target, dep):
        setup = project / '.lake/build/ir' / Path(*target.split('.')).with_suffix('.setup.json')
        artifacts = json.loads(setup.read_bytes())['importArts'][dep]
        obj, = [project / p for facet in artifacts for p in facet if p.endswith('.olean')]
        return obj

    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    aggregate = 'KernelAtlas.SC175Replay.NextFive'
    edges = {}
    for name in names:
        dep = 'KernelAtlas.X.SC175.Subslabs.' + name
        value = digest(object_path(numbers, aggregate, dep))
        if value != inputs[name]['olean_sha256']:
            raise ValueError(f'changed numerical object {name}')
        edges[dep] = value
    exact = object_path(geometry, 'SC175Consumer.NextFive', aggregate)
    expected = numbers / '.lake/build/lib/lean/KernelAtlas/SC175Replay/NextFive.olean'
    assert digest(exact) == digest(expected)
    obj = geometry / '.lake/build/lib/lean/SC175Consumer/NextFiveAtBars.olean'
    trace = json.loads(obj.with_suffix('.trace').read_bytes())
    theorem = 'NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.NextFive.at_bars'
    pattern = re.escape(f"'{theorem}' depends on axioms: [") + r'([^\]]+)\]'
    found = re.search(pattern, '\n'.join(x['message'] for x in trace['log']))
    assert found and not trace['synthetic']
    axioms = [ax.strip() for ax in found[1].split(',')]
    assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
    bound = {'theorem': theorem, 'axioms': axioms, 'olean_sha256': digest(obj),
             'aggregate_sha256': digest(exact), 'imported_physical_checks': edges}
    (workspace / 'sc175-next-five-continuous-binding.json').write_text(json.dumps(bound, indent=2) + '\n')
    print(theorem, 'uses all five audited physical objects', flush=True)


if __name__ == '__main__':
    name = 'sc175-next-five-in-original-continuous-geometry'; mark = t / (name + '.exit'); log = t / (name + '.log')
    while not mark.exists() or mark.stat().st_mtime_ns < log.stat().st_mtime_ns:
        time.sleep(30)
    if mark.read_text().strip() != '0':
        raise SystemExit('The continuous consumer build needs repair')
    check_bindings(t, t.parent / 'mub6-fourier-sc175-20261204')
