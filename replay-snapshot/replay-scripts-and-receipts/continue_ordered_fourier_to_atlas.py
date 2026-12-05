"""Use the audited ordered-edge Stage C proof for all original Fourier chart entries."""

import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

from assemble_actual_sc175_upper_join import JOINT, NEW, put
from continue_proofs_dec03 import build, done, t
from retain_ordered_fourier_stage import checked_inputs, read_audit


RECORD = t / 'fourier-four-source-upper-exclusions.json'
CANONICAL = 'fourier-source-group00-direct-exclusion'
PACKAGE = 'QatlibOpenQuestions.OpenQuestions.MUB6'
FOLDER = Path(*PACKAGE.split('.'))
ENCLOSURES = t / 'generated-97-candidate'
FITS = t / 'fourier-tube-original-normal-data'
DIRECT = t / 'fourier-tube-original-geometry/Direct97.lean'
MIXED = Path('MUB6Joint/Mixed')
RELEASE = t / '97-atlas-consumes-exclusions'
REAL_IDS = 'fourier-seed-enclosures.json.gz'
WITNESS_SHA = '75655073e5d32002e04da1d793dccc5d638cb9354411a0aa34762d654feebb01'


def source_inputs():
    evidence = gzip.decompress((NEW / 'pursuits/mub6/notes' / REAL_IDS).read_bytes())
    assert hashlib.sha256(evidence).hexdigest() == WITNESS_SHA
    records = json.loads(evidence)
    keys = [r['index'] for r in records]
    assert len(keys) == len(set(keys)) == 97
    assert keys[:4] == [2346, 2569, 2598, 2634]
    budgets = json.loads((FITS / 'exact-normal-budgets.json').read_text())
    assert [r['seed'] for r in budgets] == keys
    sources = {}
    for i in range(25):
        filename = f'Group{i:02d}.lean'
        entries = range(4*i, min(4*i+4, len(keys)))
        desired = [keys[j] for j in entries]
        for kind, root, tag in [('FourierSeedEnclosures', ENCLOSURES, 'seed'), ('FourierTube', FITS, 'fit')]:
            content = (root / filename).read_bytes()
            actual = [int(m) for m in re.findall(rf'^def {tag}(\d+)\s*:', content.decode(), re.M)]
            assert actual == desired, (kind, filename, actual, desired)
            target = FOLDER / kind / filename
            if i == 0:
                assert (NEW / target).read_bytes() == content
            else:
                sources[target] = content
    assert (NEW / FOLDER / 'FourierTube/Core.lean').read_bytes() == (FITS / 'Core.lean').read_bytes()
    sources[FOLDER / 'FourierSeedEnclosures/Whole.lean'] = (ENCLOSURES / 'Whole.lean').read_bytes()
    code = DIRECT.read_text()
    actual = [int(m) for m in re.findall(r'^  ⟨\((\d+),⟨FourierSeedReuse\.Group\d+\.seed', code, re.M)]
    assert actual == keys, (len(actual), len(keys))
    return sources, keys


def copy_joint_support():
    atlas = NEW / 'pursuits/mub6/formalization/joint'
    names = ('Core.lean', 'FourierChart.lean', 'DirectCoverage.lean')
    for name in names:
        put(JOINT / MIXED / name, (RELEASE / name).read_bytes())
    chartrows = JOINT / MIXED / 'ChartRows'
    if not chartrows.exists():
        exporter = NEW / 'pursuits/mub6/experiments/export_fourier_chart_rows.py'
        subprocess.run([sys.executable, '-B', exporter, chartrows], cwd=NEW, check=True)
    roots = ['MUB6Joint.Mixed.DirectCoverage']
    visited = set()
    while roots:
        name = roots.pop()
        if name in visited:
            continue
        visited.add(name)
        path = Path(*name.split('.')).with_suffix('.lean')
        output = JOINT / path
        if not output.exists():
            put(output, (atlas / path).read_bytes())
        imports = re.findall(r'^import (MUB6Joint\.[\w.]+)$', output.read_text(), re.M)
        roots.extend(imports)


def run(sources, keys, *, receipt_path=RECORD, first="MUB6Joint.Mixed.FourPlacedExclusion"):
    while not receipt_path.exists():
        if done(CANONICAL):
            print('The original route owns the continuation after the four exclusions.', flush=True)
            return
        time.sleep(30)
    four = json.loads(receipt_path.read_text())
    assert four['original_seeds'] == keys[:4]
    manifest = json.loads((NEW / 'lake-manifest.json').read_text())
    revision, = [p['rev'] for p in manifest['packages'] if p['name'] == 'Qatlib']
    assert revision == four['qatlib_revision']
    four_theorem = 'MUB6Joint.MixedFourier.SourceTube.four_exclude'
    base = read_audit(JOINT, first, four_theorem)
    assert base['olean_sha256'] == four['exclusion']['olean_sha256']
    for path, content in sources.items():
        put(NEW / path, content)
    for lo in range(1, 25, 4):
        group_targets = [PACKAGE + f'.FourierTube.Group{i:02d}' for i in range(lo, min(lo+4,25))]
        build(f'fourier-ordered-actual-inputs-{lo:02d}', NEW, group_targets, 8)
    native = DIRECT.read_text()
    import_original = 'import MUB6Joint.Mixed.FourPlacedExclusion\n'
    assert native.count(import_original) == 1
    direct_source = native.replace(import_original, f'import {first}\n')
    put(JOINT / MIXED / 'Direct97.lean', direct_source.encode())
    direct = 'MUB6Joint.Mixed.Direct97'
    build('fourier-ordered-all-97-source-exclusions', JOINT, [direct], 10)
    direct_theorem = 'MUB6Joint.MixedFourier.SourceTube.Complete.all_exclude'
    root = read_audit(JOINT, direct, direct_theorem)
    root['actual_imports'] = checked_inputs(JOINT, direct, [(first, JOINT)] +
        [(PACKAGE + f'.FourierTube.Group{i:02d}', None) for i in range(25)])
    assert root['actual_imports'][first] == base['olean_sha256']
    put(t / 'fourier-ordered-97-source-exclusions.json',
        (json.dumps({'seeds': keys, 'coverage': root}, indent=2) + '\n').encode())
    copy_joint_support()
    consumer = 'MUB6Joint.Mixed.DirectCoverage'
    build('fourier-ordered-original-97-in-global-atlas', JOINT, [consumer], 10)
    outer = read_audit(JOINT, consumer, 'MUB6Joint.MixedFourier.DirectAtlas.greatest')
    outer['actual_imports'] = checked_inputs(JOINT, consumer, [(direct, JOINT), ('MUB6Joint.Mixed.Core', JOINT),
                                                               ('MUB6Joint.Mixed.SeedAnchor', JOINT)])
    assert outer['actual_imports'][direct] == root['olean_sha256']
    receipt = {'original_local_exclusions': root, 'global_consumer': outer, 'closed_global_upper_bound': False}
    put(t / 'fourier-ordered-original-97-in-global-atlas.json', (json.dumps(receipt, indent=2) + '\n').encode())


if __name__ == '__main__':
    files, keys = source_inputs()
    print('Exact generated source bindings checked for', len(keys), 'published original seed identifiers.', flush=True)
    if '--run' in sys.argv:
        run(files, keys)
