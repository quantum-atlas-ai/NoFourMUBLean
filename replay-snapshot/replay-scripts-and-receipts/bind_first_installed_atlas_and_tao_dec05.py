"""Use the checked original seed as the clopen atlas anchor alongside Tao."""
from pathlib import Path
import json
import re
from shutil import copy2
from time import sleep

from bind_current_first_ball_and_tao import (
    admitted, digest, extend_owned_modules, first, joint, module_path, obj, pkg, read, release, t, tao,
    tao_receipt,
)
from continue_proofs_dec03 import build

seed_module = 'MUB6Joint.Mixed.FirstInstalled'
tao_module = 'MUB6Joint.TaoExclusion'
entry = 'MUB6Joint.Mixed.FirstInstalledTao'
theorem = 'MUB6Joint.MixedFirst.greatest_with_first_and_tao'
seed_job = 'global-supplies-the-proved-first-ball-as-fourier-anchor'


step = 'QatlibOpenQuestions.OpenQuestions.MUB6.StageCTerminalLabels'
legacy = {step, *(f'QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminal{name}'
                 for name in ('Geometry', 'Membership'))}


def verify_legacy_source(module, source, dest):
    assert module in legacy, module
    baseline = source.read_text()
    local = dest.read_text()
    baseline = baseline.removeprefix('module\n\n')
    baseline = baseline.replace('public import ', 'import ').replace('@[expose] public section\n', '')
    record = {'audited_source_sha256':digest(source), 'combined_source_sha256':digest(dest)}
    if module == step:
        labels = t/'seed0-light-qa/MUB6Joint/FirstArithmetic/Labels.lean'
        imported = obj(t/'seed0-light-qa','MUB6Joint.FirstArithmetic.Labels')
        label_event = read(imported.with_suffix('.trace'))
        assert not label_event['synthetic'] and any(Path(x)==labels for x,_ in label_event['inputs'])
        digit = re.search(r'/-- Five cyclic midpoint numerators .*?\n(def digit .*?)\n\n',
                          baseline, re.S)
        moved = re.search(r'^(def digit .*?)\n\n', labels.read_text(), re.M | re.S)
        assert digit and moved and digit[1] == moved[1], module
        baseline = baseline[:digit.start()] + baseline[digit.end():]
        local = local.removeprefix('import MUB6Joint.FirstArithmetic.Labels\n')
        record['shared_digit_source_sha256'] = digest(labels)
        record['shared_digit_olean_sha256'] = digest(imported)
    assert baseline.split() == local.split(), module
    return record


def reserve_tao_sources():
    queue = [tao_module]
    visited = set()
    shared = {}
    while queue:
        module = queue.pop()
        if module in visited:
            continue
        visited.add(module)
        rel = module_path(module)
        old, new = (tao/pkg, joint) if module.startswith('MUB6Joint.') else (tao, first)
        source, dest = old/rel, new/rel
        if dest.is_file():
            assert source.is_file(), module
            if digest(source) != digest(dest):
                shared[module] = verify_legacy_source(module, source, dest)
        else:
            dest.parent.mkdir(parents=True, exist_ok=True)
            copy2(source, dest)
        queue.extend(x for x in re.findall(r'^(?:public |meta )?import ([\w.]+)$', source.read_text(), re.M)
                     if x.startswith(('MUB6Joint.', 'QatlibOpenQuestions.')))
    extend_owned_modules(sorted({entry, *(m for m in visited if m.startswith('MUB6Joint.'))}))
    return shared


def main():
    while not admitted(seed_job):
        sleep(30)
    original = read(tao_receipt)
    assert original['qatlib_revision'] == release
    former = tao/pkg
    prior = former/'.lake/build/ir'/module_path('MUB6Joint.Mixed.WithTaoCorrected').with_suffix('.setup.json')
    artifacts = read(prior)['importArts'][tao_module]
    cached, = [former/p for group in artifacts for p in group if p.endswith('.olean')]
    old_source = former/module_path(tao_module)
    assert digest(cached) == original['tao']['olean_sha256']
    assert digest(old_source) == original['tao']['source_sha256']
    shared = reserve_tao_sources()
    build('global-mixed-uses-certified-initial-ball-and-tao', joint, [entry], 8)
    src = joint/module_path(entry)
    artifact = obj(joint, entry)
    trace = read(artifact.with_suffix('.trace'))
    assert not trace['synthetic'] and any(Path(p) == src for p, _ in trace['inputs'])
    text=' '.join('\n'.join(m['message'] for m in trace['log']).split())
    assert f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in text
    imports = read(joint/'.lake/build/ir'/module_path(entry).with_suffix('.setup.json'))['importArts']
    bound = {}
    for module in (seed_module, tao_module):
        path, = [joint/p for arr in imports[module] for p in arr if p.endswith('.olean')]
        candidate = obj(joint,module)
        if candidate.is_file():
            assert digest(path) == digest(candidate), module
        original_source = (tao/pkg if module == tao_module else joint)/module_path(module)
        assert digest(joint/module_path(module)) == digest(original_source), module
        bound[module] = {'source_sha256':digest(original_source),'olean_sha256':digest(path)}
    payload = {'qatlib_revision': release, 'theorem': theorem, 'source_sha256': digest(src),
               'olean_sha256': digest(artifact), 'actual_imports': bound,
               'previous_audited_tao_olean_sha256': original['tao']['olean_sha256'],
               'shared_legacy_module_bindings': shared,
               'axioms': ['propext','Classical.choice','Quot.sound']}
    (t/'verified-global-first-anchor-with-tao.json').write_text(json.dumps(payload,indent=2)+'\n')


if __name__ == '__main__':
    main()
