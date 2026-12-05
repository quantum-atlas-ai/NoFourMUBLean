"""Use the checked Tao orbit with all 97 original SC175 rows in one consumer."""

from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from time import sleep

from continue_proofs_dec03 import build, t
from retain_ordered_fourier_stage import build_input, read_audit


repo = t.parent / 'mub6-fourier-sc175-20261204'
joint = t / 'sc175-upper-four-source-joint'
geometry = t / 'sc175-upper-shared-geometry'
original = t / 'tao-current-lock-oq'
original_joint = original / '.lake/mub6-joint/work/package'
pending = t / 'mub6-97-with-audited-tao'
tao_module = 'MUB6Joint.TaoExclusion'
old_global = 'MUB6Joint.Mixed.WithTaoCorrected'
cover = 'MUB6Joint.Mixed.Direct97Coverage'
entry = 'MUB6Joint.Mixed.Direct97WithTao'
theorem = 'MUB6Joint.MixedFourier.Direct97.greatest_with_tao'
lock = '93adf0b6c772cbd59b1197a7b3b9135548edb82f'
tao_receipt = repo / 'pursuits/mub6/notes/tao-current-lock-global-consumer.json'
fourier_receipt = t / 'fourier-exact-roots-97-local-and-global.json'


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def path(module):
    return Path(*module.split('.')).with_suffix('.lean')


def write(output, data):
    if output.is_file():
        assert output.read_bytes() == data, output
    else:
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open('xb') as handle:
            handle.write(data)


def current_lock(project):
    [observed] = [p['rev'] for p in read(project / 'lake-manifest.json')['packages'] if p['name'] == 'Qatlib']
    assert observed == lock


def coverage_source():
    return '''import MUB6Joint.Mixed.Direct97Coverage
import MUB6Joint.TaoExclusion
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Direct97
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology Hadamard6
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibDev.OpenQuestions.MUB6

/-- The original Fourier rows and the checked Tao orbit both enter the global atlas proof. -/
theorem greatest_with_tao (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows c1 other) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows c1 other) Mixed.noRecords E e)) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 :=
  greatest c1 other E hs he MUB6Joint.tao_excludes

#print axioms greatest_with_tao
run_cmd do
  for ax in ← Lean.collectAxioms ``greatest_with_tao do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.Direct97
'''.encode()


def preflight():
    current_lock(joint)
    current_lock(original_joint)
    receipt = read(tao_receipt)
    tao = receipt['tao']
    assert receipt['qatlib_revision'] == lock and tao['theorem'] == 'MUB6Joint.tao_excludes'
    assert sha(original_joint / path(tao_module)) == tao['source_sha256']
    assert sha(build_input(original_joint, old_global, tao_module)) == tao['olean_sha256']
    for name, expected in receipt['tao_classifier_imports'].items():
        assert sha(original / path(name)) == expected['source_sha256']
        assert sha(build_input(original_joint, old_global, name)) == expected['olean_sha256']

    source_geometry = original / '.lake/mub6-upstream/lean'
    for name in ('NoFourMUBs.StageC.Assembly', 'NoFourMUBs.Invariance'):
        assert sha(source_geometry / path(name)) == sha(geometry / 'lean' / path(name))
    package = '.lake/packages/hadamard6_formal'
    name = 'Hadamard6.TaoAtlas'
    assert sha(original_joint / package / path(name)) == sha(geometry / package / path(name))

    waiting = [tao_module]
    records = {}
    while waiting:
        name = waiting.pop()
        if name in records:
            continue
        if name.startswith('MUB6Joint.'):
            origin, dest = original_joint, joint
        elif name.startswith('QatlibOpenQuestions.'):
            origin, dest = original, repo
        else:
            continue
        name_path = path(name)
        source = (origin / name_path).read_bytes()
        installed = dest / name_path
        if installed.is_file():
            assert installed.read_bytes() == source, name
        write(pending / name_path, source)
        records[name] = sha(pending / name_path)
        imports = re.findall(r'^(?:(?:public|meta|private|all) )*import ([\w.]+)', source.decode(), re.M)
        waiting.extend(imports)
    write(pending / path(entry), coverage_source())
    records[entry] = sha(pending / path(entry))
    print('Prepared', len(records), 'source modules with the verified Tao closure.', flush=True)
    return records


def consume(staged):
    while not fourier_receipt.is_file():
        sleep(30)
    original_coverage = read(fourier_receipt)
    assert len(original_coverage['original_indices']) == 97
    staged_config = read(t / 'mub6-current-97-after-original-roots/source-bindings.json')
    assert original_coverage['original_indices'] == staged_config['original_indices']
    proved = read_audit(joint, cover, original_coverage['global']['theorem'])
    assert proved['olean_sha256'] == original_coverage['global']['olean_sha256']
    for name, expected in staged.items():
        relative = path(name)
        file = pending / relative
        assert sha(file) == expected
        write((joint if name.startswith('MUB6Joint.') else repo) / relative, file.read_bytes())
    build('fourier-97-and-exact-tao-coverage', joint, [entry], 8)
    result = read_audit(joint, entry, theorem)
    result['actual_imports'] = {
        cover: sha(build_input(joint, entry, cover)),
        tao_module: sha(build_input(joint, entry, tao_module)),
    }
    assert result['actual_imports'][cover] == proved['olean_sha256']
    assert result['actual_imports'][tao_module] == read(tao_receipt)['tao']['olean_sha256']
    result['original_indices'] = original_coverage['original_indices']
    result['qatlib_revision'] = lock
    (t / 'fourier-97-and-checked-tao-global-consumer.json').write_text(
        json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    staged = preflight()
    if sys.argv[1:] == ['--run']:
        consume(staged)
