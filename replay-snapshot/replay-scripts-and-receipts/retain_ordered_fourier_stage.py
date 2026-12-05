"""Bind the alternate four-seed exclusion to its exact arithmetic and geometry objects."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

from assemble_actual_sc175_upper_join import EDGES, GEO, JOINT, NEW, NUMBERS
from continue_proofs_dec03 import done, t


FINAL = 'fourier-four-source-upper-exclusions'
CANONICAL = 'fourier-source-group00-direct-exclusion'
MAX_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
PREFIX = 'NoFourMUBs.KernelAtlas.X.SC175'


def module_path(module):
    return Path(*module.split('.'))


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def build_input(project, module, dependency):
    path = project / '.lake/build/ir' / module_path(module).with_suffix('.setup.json')
    imports = json.loads(path.read_text())['importArts']
    obj, = [project / f for group in imports[dependency] for f in group if f.endswith('.olean')]
    return obj


def read_audit(project, module, theorem):
    path = module_path(module)
    source = project / path.with_suffix('.lean')
    obj = project / '.lake/build/lib/lean' / path.with_suffix('.olean')
    trace = json.loads(obj.with_suffix('.trace').read_bytes())
    assert not trace['synthetic'] and any(p == str(source) for p, _ in trace['inputs'])
    log = '\n'.join(m['message'] for m in trace['log'])
    match = re.search(re.escape(f"'{theorem}' depends on axioms: [") + r'([^\]]+)\]', log)
    assert match is not None, theorem
    axioms = [a.strip() for a in match[1].split(',')]
    assert set(axioms) <= MAX_AXIOMS
    output, = trace['outputs']['o']
    cache = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts' / output
    assert digest(cache) == digest(obj)
    return {'theorem': theorem, 'source_sha256': digest(source), 'olean_sha256': digest(obj), 'axioms': axioms}


def checked_inputs(project, module, dependencies):
    hashes = {}
    for dependency, owner in dependencies:
        actual = build_input(project, module, dependency)
        hashes[dependency] = digest(actual)
        if owner is not None:
            known = owner / '.lake/build/lib/lean' / module_path(dependency).with_suffix('.olean')
            assert hashes[dependency] == digest(known), dependency
    return hashes


def receipt():
    joint = 'MUB6Joint.Mixed.FourPlacedExclusion'
    original = 'MUB6Joint.Mixed.FourPlaced'
    stage = 'SC175Consumer.StageUpper'
    cover = 'SC175Consumer.AllAtBars'
    rows = 'KernelAtlas.X.SC175.UpperPairs.Rows.All'
    tree = 'KernelAtlas.SC175Replay.AllRootChecks'
    chart = 'QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group00'
    decl = 'MUB6Joint.MixedFourier.SourceTube.four_exclude'
    full = read_audit(JOINT, joint, decl)
    consumer = read_audit(GEO, stage, PREFIX + '.UpperPairs.stage_at_bars')
    phase_cover = read_audit(GEO, cover, PREFIX + '.CoverReplay.all_at_bars')
    read_audit(JOINT, original, 'MUB6Joint.MixedFourier.SourceTube.original_four')
    checks = read_audit(EDGES, rows, PREFIX + '.UpperPairs.edges_checked')
    roots = read_audit(NUMBERS, tree, PREFIX + '.ReplayRoots.all_roots')
    row_core = 'KernelAtlas.SC175Replay.Numerics'
    row_data = 'KernelAtlas.SC175Replay.Data'
    common = [(row_core, NUMBERS), (row_data, NUMBERS)]
    full['actual_imports'] = checked_inputs(JOINT, joint, [(stage, GEO), (original, JOINT), (chart, None)])
    consumer['actual_imports'] = checked_inputs(GEO, stage, [(cover, GEO), (rows, EDGES), *common])
    phase_cover['actual_imports'] = checked_inputs(GEO, cover, [(tree, NUMBERS), *common])
    checks['actual_imports'] = checked_inputs(EDGES, rows, common)
    roots['actual_imports'] = checked_inputs(NUMBERS, tree, common)
    manifest = json.loads((JOINT / 'lake-manifest.json').read_text())
    revision, = [p['rev'] for p in manifest['packages'] if p['name'] == 'Qatlib']
    assert revision == '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
    available = subprocess.check_output(['git', '-C', JOINT / '.lake/packages/Qatlib', 'rev-parse', 'HEAD'],
                                        text=True).strip()
    assert available == revision
    seeds = [2346, 2569, 2598, 2634]
    fits = (NEW / module_path(chart).with_suffix('.lean')).read_text()
    assert all(f'fit{i}' in fits for i in seeds)
    return {'qatlib_revision': revision, 'original_seeds': seeds, 'exclusion': full,
            'stage_c': consumer, 'continuous_phase_cover': phase_cover,
            'ordered_physical_pairs': checks, 'arithmetic_phase_roots': roots}


if __name__ == '__main__':
    while not done(FINAL):
        if done(CANONICAL):
            raise SystemExit('The original route already provided all four exclusions.')
        time.sleep(30)
    data = receipt()
    out = t / 'fourier-four-source-upper-exclusions.json'
    raw = json.dumps(data, indent=2) + '\n'
    if out.exists():
        assert out.read_text() == raw
    else:
        out.write_text(raw)
    print(data['exclusion']['theorem'], data['exclusion']['olean_sha256'], flush=True)
