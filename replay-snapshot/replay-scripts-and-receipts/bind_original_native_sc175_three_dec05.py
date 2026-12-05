"""Use three audited native SC175 root objects in the original geometric proof."""

import json
from pathlib import Path
import re
import sys

from continue_native_sc175_windows_at_published import body, digest, read
from continue_proofs_dec03 import build, t, w


project = w / '.lake/mub6-upstream'
geometry = t / 'sc175-native-shared-geometry' / 'SC175Consumer'
numbers = t / 'sc175-light-qa' / 'KernelAtlas/SC175Replay'
parent = Path('KernelAtlas/X/SC175')
owner = 'KernelAtlas.X.SC175'
theorem = 'NoFourMUBs.KernelAtlas.X.SC175.NativeRecovered.recovered_at_bars'
name = parent / 'NativeRecovered'
key = 'sc175-use-three-native-roots-at-published-radii'
notes = t.parent / 'mub6-fourier-sc175-20261204/pursuits/mub6/notes'
index = notes / 'sc175-audited-root-object-index-dec05.json'
whitelist = {'propext', 'Classical.choice', 'Quot.sound'}


def local_source(path):
    return project / 'kernel_atlas/lean' / path


def root_inputs():
    selected = {}
    for cell, entry in read(index)['native'].items():
        row, col = map(int, cell.removeprefix('Cell').split('_'))
        pinned = read(notes.parent.parent.parent / entry['receipt'])
        closure = pinned['source_files']
        assert all(digest(local_source(path)) == sha for path, sha in closure.items())
        root = parent / 'Subslabs' / cell
        obj = project / '.lake/build/lib/lean' / root.with_suffix('.olean')
        trace = obj.with_suffix('.trace')
        trace_data = read(trace)
        assert not trace_data['synthetic'] and digest(trace) == entry['trace_sha256']
        assert digest(obj) == entry['olean_sha256']
        assert any(f"'{entry['theorem']}' depends on axioms: [propext]" in item['message']
                   for item in trace_data['log'])
        selected[row, col] = cell, entry
    assert sorted(selected) == [(0, 7), (0, 9), (0, 11)]
    return dict(sorted(selected.items()))


def install(selected):
    label_owner = f'import {owner}.L2Data'
    sources = {
        'NativeLabelChecks': (numbers / 'LabelChecks.lean').read_text().replace(
            'import KernelAtlas.SC175Replay.Data', label_owner),
        'NativeWindow': (numbers / 'Window.lean').read_text().replace(
            'import KernelAtlas.SC175Replay.Data',
            label_owner + '\nimport KernelAtlas.Tangent2L'),
        'NativeOperator': (geometry / 'PublishedOperator.lean').read_text(),
        'NativeParams': '''import KernelAtlas.X.SC175.T2Data
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas

/-- Check the tangent parameters in the original native numerical definitions. -/
theorem native_parameters : T2ParOK cfg pq t2cfg tq2 := by decide +kernel

#print axioms native_parameters
run_cmd do
  for ax in ← Lean.collectAxioms ``native_parameters do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175
''',
    }
    native_at_bar = (geometry / 'WindowAtPublished.lean').read_text()
    native_at_bar = native_at_bar.replace(
        'import SC175Consumer.CoverFromAuditedParams\nimport KernelAtlas.SC175Replay.Window',
        '\n'.join(f'import {owner}.{module}' for module in
                  ('NativeParams', 'NativeLabelChecks', 'NativeOperator', 'NativeWindow')),
    )
    sources['NativeAtBars'] = native_at_bar.replace(
        'exact subL_sound parOK parameter_check',
        'exact subL_sound parOK native_parameters',
    )
    sources['NativeRecovered'] = body(selected).replace(
        'import SC175Consumer.WindowAtPublished', f'import {owner}.NativeAtBars',
    ).replace(
        'namespace NoFourMUBs.KernelAtlas.X.SC175.AuditCover',
        'namespace NoFourMUBs.KernelAtlas.X.SC175.NativeRecovered',
    ).replace(
        'end NoFourMUBs.KernelAtlas.X.SC175.AuditCover',
        'end NoFourMUBs.KernelAtlas.X.SC175.NativeRecovered',
    ).replace(
        '  window_at_bars (recovered.get i)', '  AuditCover.window_at_bars (recovered.get i)',
    )
    for module, source in sources.items():
        assert not re.search(r'^import (?:SC175Consumer|KernelAtlas\.SC175Replay)\.', source, re.M)
        destination = local_source(parent / (module + '.lean'))
        if destination.is_file():
            assert destination.read_text() == source, destination
        else:
            with destination.open('x') as handle:
                handle.write(source)


def audit(selected):
    obj = project / '.lake/build/lib/lean' / name.with_suffix('.olean')
    trace = obj.with_suffix('.trace')
    log = read(trace)
    source = local_source(name.with_suffix('.lean'))
    assert not log['synthetic'] and any(p == str(source) for p, _ in log['inputs'])
    action = re.escape(f"'{theorem}' depends on axioms:") + r'\s*\[([^\]]+)\]'
    text = '\n'.join(x['message'] for x in log['log'])
    result = re.search(action, text)
    assert result and set(re.findall(r'[\w.]+', result[1])) == whitelist
    setup = read(project / '.lake/build/ir' / name.with_suffix('.setup.json'))
    roots = {}
    for cell, incoming in selected.values():
        path, = [project / item for facet in setup['importArts'][f'{owner}.Subslabs.{cell}']
                 for item in facet if item.endswith('.olean')]
        assert digest(path) == incoming['olean_sha256']
        roots[cell] = dict(imported_olean_sha256=digest(path),
                           source_sha256=incoming['source_sha256'], words=incoming['words'])
    report = dict(theorem=theorem, axioms=sorted(whitelist), exact_roots=roots,
                  source_sha256=digest(source), olean_sha256=digest(obj), trace_sha256=digest(trace))
    (t / 'sc175-three-native-windows-continuous-dec05.json').write_text(
        json.dumps(report, indent=2) + '\n')
    print(theorem, sorted(roots), flush=True)


if __name__ == '__main__':
    exact = root_inputs()
    install(exact)
    print('Prepared the native consumer for', sorted(exact), flush=True)
    if sys.argv[1:] == ['--run']:
        build(key, project, [f'{owner}.NativeRecovered'], 6)
        audit(exact)
