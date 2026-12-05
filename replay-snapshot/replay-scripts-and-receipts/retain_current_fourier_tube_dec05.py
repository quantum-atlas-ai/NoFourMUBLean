"""Record the original four affine representatives and checked SC175 classifications."""

import json
from pathlib import Path
import re
import subprocess

from continue_proofs_dec03 import t


repo = t.parent / 'mub6-fourier-sc175-20261204'
work = t / 'sc175-upper-four-source-joint'
geo = t / 'sc175-upper-shared-geometry'
archive = repo / 'pursuits/mub6/formalization/joint'
folder = 'MUB6Joint.Mixed.'
fourier = 'MUB6Joint.MixedFourier'
source_tube = fourier + '.SourceTube.'
whitelist = {'propext', 'Classical.choice', 'Quot.sound'}
cache = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    from hashlib import sha256
    return sha256(path.read_bytes()).hexdigest()


def proof_path(name):
    return Path(*name.split('.'))


def olean(project, name):
    return project / '.lake/build/lib/lean' / proof_path(name).with_suffix('.olean')


def inputs(project, name):
    config = project / '.lake/build/ir' / proof_path(name).with_suffix('.setup.json')
    assert read(config)['name'] == name
    return read(config)['importArts']


def actual(inputs, name, project):
    [path] = [project / x for part in inputs[name] for x in part if x.endswith('.olean')]
    return sha(path)


def proof(name, wanted):
    source = work / proof_path(name).with_suffix('.lean')
    compiled = olean(work, name)
    trace = compiled.with_suffix('.trace')
    data = read(trace)
    assert not data['synthetic'] and any(p == str(source) for p, _ in data['inputs'])
    assert trace.stat().st_mtime_ns >= source.stat().st_mtime_ns
    [output] = data['outputs']['o']
    obj_hash = sha(compiled)
    assert obj_hash == sha(cache / output)
    message = '\n'.join(item['message'] for item in data['log'])
    audits = {}
    for theorem in wanted:
        match = re.search(re.escape(f"'{theorem}' depends on axioms:") + r'\s*\[([^\]]+)\]', message)
        assert match and set(re.findall(r'[\w.]+', match[1])) == whitelist, theorem
        audits[theorem] = sorted(whitelist)
    setup = inputs(work, name)
    imports = {}
    for dependency in re.findall(
        r'^import ((?:MUB6Joint|QatlibOpenQuestions|SC175Consumer|KernelAtlas|NoFourMUBs)\.[\w.]+)$',
        source.read_text(), re.M,
    ):
        imports[dependency] = actual(setup, dependency, work)
        if dependency.startswith(folder):
            assert imports[dependency] == sha(olean(work, dependency)), dependency
        elif dependency.startswith('SC175Consumer.'):
            assert imports[dependency] == sha(olean(geo, dependency)), dependency
    return source, {'source_sha256': sha(source), 'trace_sha256': sha(trace),
                    'olean_sha256': obj_hash, 'audited_theorems': audits, 'actual_imports': imports}


def verify_scope(data, name):
    if name != 'FourPlacedRecovered':
        return
    note = read(repo / 'pursuits/mub6/notes/sc175-106-continuous-original-bars.json')
    recovered = 'SC175Consumer.RecoveredBars106'
    assert data['actual_imports'][recovered] == note['retained_sources']['RecoveredBars106']['olean_sha256']
    assert len(note['actual_root_checks']) == 106
    data['original_windows'] = 106
    data['original_hint_words'] = note['total_hint_words']


def retain():
    manifest = read(work / 'lake-manifest.json')
    [qatlib] = [p['rev'] for p in manifest['packages'] if p['name'] == 'Qatlib']
    assert qatlib == '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
    observed = subprocess.check_output(['git', '-C', work / '.lake/packages/Qatlib', 'rev-parse', 'HEAD'],
                                       text=True).strip()
    assert observed == qatlib
    seeds = [2346, 2569, 2598, 2634]
    chart_name = 'QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group00'
    chart = repo / proof_path(chart_name).with_suffix('.lean')
    chart_text = chart.read_text()
    assert all(f'fit{i}' in chart_text for i in seeds)
    installed = olean(repo, chart_name)
    trace = read(installed.with_suffix('.trace'))
    if not trace['synthetic']:
        assert any(item == str(chart) for item, _ in trace['inputs'])
    [output] = [item for item in trace['outputs']['o'] if item.endswith('.olean')]
    assert sha(cache / output) == actual(inputs(work, folder + 'FourPlaced'), chart_name, work)
    modules = {
        'FourierCoordinatesData': (),
        'FourierNorms': (fourier + '.margin', fourier + '.tang_bound'),
        'SourceTubeHorizontal': (),
        'SourceTubeLinear': (),
        'SourceTube': (source_tube + 'fitted',),
        'FourPlaced': (source_tube + 'original_four',),
        'FourPlacedWindow': (source_tube + 'four_on_windows',),
        'FourPlacedRecovered': (source_tube + 'four_on_recovered',),
    }
    payload = {}
    for short, audited in modules.items():
        now = folder + short
        payload[now] = proof(now, audited)
        verify_scope(payload[now][1], short)
    old = archive / proof_path(folder + 'SourceTube').with_suffix('.lean')
    decl = r'^(?:(?:noncomputable|private) )?(?:theorem|def|abbrev) ([\w.]+)'
    existing = set(re.findall(decl, old.read_text(), re.M))
    current = {d for src, _ in payload.values() for d in re.findall(decl, src.read_text(), re.M)}
    assert existing <= current
    checked = {}
    for name, (source, result) in payload.items():
        destination = archive / proof_path(name).with_suffix('.lean')
        if name != folder + 'SourceTube' and destination.is_file():
            assert destination.read_bytes() == source.read_bytes()
        else:
            destination.write_bytes(source.read_bytes())
        assert sha(destination) == result['source_sha256']
        checked[name] = result
    report = {'qatlib_revision': qatlib, 'original_seed_ids': seeds,
              'fit_source_sha256': sha(chart), 'fit_olean_sha256': sha(cache / output),
              'fit_reused_last_local_trace': trace['synthetic'], 'fit_lake_dependency_hash': trace['depHash'],
              'scope': 'Four original affine representatives and continuous classification in 106 original SC175 windows.',
              'proofs': checked}
    out = repo / 'pursuits/mub6/notes/fourier-four-enclosures-recovered-windows.json'
    out.write_text(json.dumps(report, indent=2) + '\n')
    print(seeds, len(checked), report['scope'], flush=True)


if __name__ == '__main__':
    retain()
