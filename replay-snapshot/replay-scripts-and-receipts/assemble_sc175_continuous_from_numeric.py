"""Lift all released SC175 root checks through the original continuous-cover proof."""

from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import time

from continue_proofs_dec03 import build, done, t


NUMBERS = t / 'sc175-light-qa'
GEOMETRY = t / 'sc175-native-shared-geometry'
UPSTREAM = t.parent / 'mub6-intake-20261201/no-four'
PIN = '827b48379bf52fc0272654afe54f682f7eb77036'
LIB = Path('KernelAtlas/X/SC175')
COORDINATES = [(i, j) for i in range(12) for j in range(12)]
MARK = 'fourier-source-group00-direct-exclusion'
PREFIX = 'NoFourMUBs.KernelAtlas.X.SC175'
SCRIPT_ARG = '--run'
ASSERT_AXIOMS = '''
#print axioms {name}
run_cmd do
  for ax in ← Lean.collectAxioms ``{name} do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
'''


def fixed_source():
    path = Path('kernel_atlas/lean') / LIB / 'CoverH2.lean'
    raw = subprocess.check_output(['git', '-C', UPSTREAM, 'show', f'{PIN}:{path}'])
    return raw.decode(), hashlib.sha256(raw).hexdigest()


def write(path, text):
    if path.exists():
        assert path.read_text() == text, path
    else:
        path.write_text(text)


def generate():
    full, digest = fixed_source()
    opening = f'namespace {PREFIX}'
    closing = f'end {PREFIX}'
    start = full.index('\ntheorem hsubs :')
    geometry = full.index('\ntheorem coverT2 ', start)
    finish = full.index('\n' + closing, geometry)
    parameters_start = full.index('\n\ntheorem t2parOK', full.index(opening))
    parameters = full[parameters_start:start].strip()
    parameters = re.sub(r'^theorem ', 'private theorem ', parameters, flags=re.M)
    original_root_pairs = full[start:geometry].strip()
    coords = [(int(i), int(j)) for i, j in re.findall(r'sub2_(\d+)_(\d+)', original_root_pairs)]
    assert coords == COORDINATES
    predicate = original_root_pairs.removeprefix('theorem hsubs : ').split(' := by\n')[0]
    assert predicate.startswith('∀ c1 ∈ L1, ∀ c2 ∈ L2,')
    geom = full[geometry:finish].strip()
    geom = geom.replace('theorem coverT2 {rH', '/-- Recover continuous coverage of every phase from the released root checks. -/\n'
                        'theorem cover_from_checks\n    (hsubs : ' + predicate + ')\n    {rH')
    bounds = '''/-- The full SC175 phase cover at the published operator and four radii. -/
theorem covered_at_bars
    (hsubs : ''' + predicate + ''') :
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  cover_from_checks hsubs (Rat.cast_nonneg.mpr (by decide +kernel)) NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.SourceOperator.source_op
    le_rfl le_rfl le_rfl le_rfl le_rfl
'''
    header = '''import KernelAtlas.X.SC175.L2Data
import KernelAtlas.Tangent2L
import SC175Consumer.PublishedOperator
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
'''
    new_open = opening + '.CoverReplay'
    opens = 'open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas\n\n'
    primitive = header + '\n' + new_open + '\n' + opens + parameters + '\n\n' + geom + '\n\n' + bounds
    primitive += ASSERT_AXIOMS.format(name='covered_at_bars') + '\n' + closing + '.CoverReplay\n'
    write(GEOMETRY / 'SC175Consumer/CoverReplay.lean', primitive)

    all_checks_module = 'KernelAtlas.SC175Replay.AllRootChecks'
    imports = ''.join(f'import KernelAtlas.X.SC175.Subslabs.Cell{i:02d}_{j:02d}\n' for i, j in COORDINATES)
    numbers = imports + '''import Lean.Elab.Tactic.RCases
import Lean.Elab.Tactic.Simp
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

''' + opening + '.ReplayRoots\nopen NoFourMUBs.KernelAtlas\n\n'
    numbers += '/-- All explicitly named released root-pair checks, in source order. -/\n'
    original_header, terminal = original_root_pairs.split('\n  exacts [')
    assert terminal.count('⟨_, sub2_') == len(COORDINATES)
    numbers += original_header.replace('theorem hsubs', 'theorem all_roots') + '\n'
    numbers += '\n'.join(f'  · exact ⟨_, sub2_{i}_{j}⟩' for i, j in COORDINATES) + '\n'
    numbers += ASSERT_AXIOMS.format(name='all_roots') + '\n' + closing + '.ReplayRoots\n'

    final = f'''import {all_checks_module}
import SC175Consumer.CoverReplay
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
{new_open}
{opens}/-- Every phase of the original SC175 admissible set is covered at the published bounds. -/
theorem all_at_bars :
    ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  covered_at_bars ReplayRoots.all_roots
'''
    final += ASSERT_AXIOMS.format(name='all_at_bars') + '\n' + closing + '.CoverReplay\n'
    output = t / 'sc175-all-continuous-cover-inputs-v2'
    output.mkdir(exist_ok=True)
    write(output / 'AllRootChecks.lean', numbers)
    write(output / 'AllAtBars.lean', final)
    print('Original continuous-cover source:', digest, 'explicit root pairs:', len(coords), flush=True)
    return numbers, final


def input_objects():
    base = NUMBERS / '.lake/build/lib/lean' / LIB / 'Subslabs'
    modules = {}
    for i, j in COORDINATES:
        name = f'Cell{i:02d}_{j:02d}'
        log = base / f'{name}.trace'
        obj = base / f'{name}.olean'
        if not (log.exists() and obj.exists()):
            return None
        data = json.loads(log.read_text())
        assert not data['synthetic']
        thm = f"'{PREFIX}.sub2_{i}_{j}' depends on axioms: [propext]"
        assert any(thm in x['message'] for x in data['log']), name
        modules[name] = hashlib.sha256(obj.read_bytes()).hexdigest()
    return modules


def run(numbers, final):
    while (inputs := input_objects()) is None:
        if done(MARK):
            return
        time.sleep(30)
    write(NUMBERS / 'KernelAtlas/SC175Replay/AllRootChecks.lean', numbers)
    build('sc175-all-original-root-pairs-light', NUMBERS, ['KernelAtlas.SC175Replay.AllRootChecks'], 4)
    setup = NUMBERS / '.lake/build/ir/KernelAtlas/SC175Replay/AllRootChecks.setup.json'
    modules = json.loads(setup.read_text())['importArts']
    for name, digest in inputs.items():
        target, = [NUMBERS / f for group in modules[f'KernelAtlas.X.SC175.Subslabs.{name}']
                   for f in group if f.endswith('.olean')]
        assert hashlib.sha256(target.read_bytes()).hexdigest() == digest, name
    write(GEOMETRY / 'SC175Consumer/AllAtBars.lean', final)
    build('sc175-all-original-continuous-at-bars', GEOMETRY, ['SC175Consumer.AllAtBars'], 8)
    obj = GEOMETRY / '.lake/build/lib/lean/SC175Consumer/AllAtBars.olean'
    trace = json.loads(obj.with_suffix('.trace').read_text())
    theorem = f'{PREFIX}.CoverReplay.all_at_bars'
    msg = '\n'.join(x['message'] for x in trace['log'])
    match = re.search(re.escape(f"'{theorem}' depends on axioms: [") + r'([^\]]+)\]', msg)
    assert match is not None and not trace['synthetic']
    axioms = [s.strip() for s in match[1].split(',')]
    assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
    data = {'theorem': theorem, 'axioms': axioms, 'olean_sha256': hashlib.sha256(obj.read_bytes()).hexdigest(),
            'original_root_objects': inputs}
    write(t / 'sc175-all-continuous-at-bars.json', json.dumps(data, indent=2) + '\n')


if __name__ == '__main__':
    sources = generate()
    if SCRIPT_ARG in sys.argv:
        run(*sources)
