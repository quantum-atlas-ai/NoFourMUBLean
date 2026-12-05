"""Record only the native candidate classification ranges completed in Tao batch 44."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

from continue_proofs_dec03 import t, r

prefix = 'QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.'
ranges = ((393216, 409600), (409600, 425984))
evidence = json.loads((t / 'tao-local044-inputs.json').read_bytes())
assert evidence['batch'] == 44 and evidence['job']['level'] == 48
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
artifacts = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'
manifest = {x['name']: x['rev'] for x in json.loads((r / 'lake-manifest.json').read_bytes())['packages']}
assert all(manifest[name] == pin for name, pin in evidence['pins'].items())
for name, pin in evidence['pins'].items():
    actual = subprocess.check_output(['git', '-C', r / '.lake/packages' / name, 'rev-parse', 'HEAD'],
                                     text=True).strip()
    assert actual == pin, name
objects = []
for start, stop in ranges:
    module = prefix + f'Range48From{start}'
    path = Path(*module.split('.'))
    source = r / path.with_suffix('.lean')
    expected = evidence['inputs'][path.with_suffix('.lean').as_posix()]
    assert sha(source) == expected
    text = source.read_text()
    declaration = f'QatlibOpenQuestions.MUB6.TaoRefined.M48Range{start}to{stop}.all_originals'
    signature = f'theorem all_originals (n : Nat) (hlo : {start} ≤ n) (hhi : n < {stop}) : Classified level48 n'
    assert signature in text and 'Lean.collectAxioms ``all_originals' in text
    assert '#[``propext, ``Classical.choice, ``Quot.sound].contains a' in text
    obj = r / '.lake/build/lib/lean' / path.with_suffix('.olean')
    trace = json.loads(obj.with_suffix('.trace').read_bytes())
    assert not trace['synthetic']
    source_hash, = [h for p, h in trace['inputs'] if p == str(source.resolve())]
    artifact, = [p for p in trace['outputs']['o'] if p.endswith('.olean')]
    assert sha(obj) == sha(artifacts / artifact)
    assert re.search(r'Built '+re.escape(module)+r' \(\d+s\)', (t / 'tao-independent-044.log').read_text())
    objects.append({'module': module, 'theorem': declaration, 'start': start, 'stop': stop,
                    'source_sha256': expected, 'lake_input': source_hash, 'olean_sha256': sha(obj)})

receipt = {'batch': 44, 'level': 48, 'source_commit': evidence['source_commit'],
           'source_archive_sha256': evidence['source_archive_sha256'], 'pins': evidence['pins'],
           'toolchain': (r / 'lean-toolchain').read_text().strip(), 'candidate_ranges': objects,
           'scope': 'Both original candidate ranges passed the native Lean build including their transitive axiom gates. The physical adapters have separate build targets.',
           'axiom_gate': ['propext', 'Classical.choice', 'Quot.sound']}
result = t / 'tao-044-candidate-ranges-native.json'
result.write_text(json.dumps(receipt, indent=2) + '\n')
print('Certified both kernel candidate ranges from', ranges[0][0], 'to', ranges[-1][1], flush=True)
