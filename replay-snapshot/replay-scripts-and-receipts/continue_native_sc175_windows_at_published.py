"""Transfer cached exact integer checks to continuous coverage at the published bars."""
import json
import re
from hashlib import sha256
from pathlib import Path
import time

from assemble_sc175_from_both_replays import fresh_artifact
from assemble_sc175_continuous_from_numeric import NUMBERS, PREFIX
from continue_proofs_dec03 import build, t

geometry = t / 'sc175-native-shared-geometry'
union = t / 'sc175-union-exact-accepted-roots.json'
tail = t / 'sc175-light-tail-replay'
key = 'sc175-cover-from-audited-five-window-parameters'
root_prefix = 'KernelAtlas.X.SC175.Subslabs.'
namespace = PREFIX + '.AuditCover'

root_sources = 'KernelAtlas/X/SC175/Subslabs'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def ready():
    receipt = t / (key + '.exit')
    log = t / (key + '.log')
    while not (receipt.exists() and log.exists() and receipt.stat().st_mtime_ns >= log.stat().st_mtime_ns):
        time.sleep(30)
    if receipt.read_text().strip() != '0':
        raise RuntimeError(f'Inspect {log} before applying the window transfer')


def checked_inputs():
    results = {}
    for cell, proof in sorted(read(union).items()):
        row, col = map(int, cell.removeprefix('Cell').split('_'))
        if cell != f'Cell{row:02d}_{col:02d}' or not (0 <= row < 12 and 0 <= col < 12):
            raise ValueError(cell)
        project = {'primary': NUMBERS, 'tail': tail}[proof['owner']]
        source = Path(root_sources) / (cell + '.lean')
        assert digest(project / source) == proof['source_sha256'] == digest(NUMBERS / source)
        check = fresh_artifact(project, cell, f'{PREFIX}.sub2_{row}_{col}')
        assert check is not None and check == proof['olean_sha256']
        results[row, col] = cell, proof
    assert (3, 10) in results
    return results


def body(results):
    imports = 'import SC175Consumer.WindowAtPublished\n' + ''.join(
        f'import {root_prefix}{cell}\n' for cell, _ in results.values())
    entries = ',\n   '.join(
        f'⟨⟨{row}, by change {row} < 12; decide⟩, ⟨{col}, by change {col} < 12; decide⟩, ⟨hs_{row}_{col}, sub2_{row}_{col}⟩⟩'
        for row, col in results)
    coords = ', '.join(f'({row},{col})' for row, col in results)
    return imports + '''
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ''' + namespace + '''
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open ReplayWindows (Window)

/-- Certified root windows in their original index order. -/
noncomputable def recovered : List Window :=
  [''' + entries + ''']

/-- Every checked window is tied to its original pair of root indices. -/
theorem coordinates : recovered.map (fun w => (w.first.val,w.second.val)) = [''' + coords + '''] := rfl

/-- Apply the physical cover to the exact published roots and radii. -/
theorem recovered_at_bars (i : Fin recovered.length) (β : I6 → ℝ) (h0 : β j0 = 0)
    (h1 : |β m1 - (L1.get (recovered.get i).first).k / 192| ≤ 2^3 / 192)
    (h2 : |β m2 - (L2.get (recovered.get i).second).k / 192| ≤ 2^3 / 192)
    (cube : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    Covered (Pmat tab.pq) (Tmat tcfg2 tq2) tq2.rHbar tq2.nbar pq.rbar pq.rFbar cfg.W0 (leafL labs2) β :=
  window_at_bars (recovered.get i) β h0 h1 h2 cube

#print axioms recovered_at_bars
run_cmd do
  for ax in ← Lean.collectAxioms ``recovered_at_bars do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end ''' + namespace + '\n'


def audit(path, results):
    source = geometry / 'SC175Consumer' / path
    olean = geometry / '.lake/build/lib/lean/SC175Consumer' / path.with_suffix('.olean')
    trace = read(olean.with_suffix('.trace'))
    theorem = namespace + '.recovered_at_bars'
    assert not trace['synthetic'] and any(Path(f) == source for f, _ in trace['inputs'])
    assert any(f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in re.sub(r'\s+', ' ', x['message'])
               for x in trace['log'])
    setup = read(geometry / '.lake/build/ir/SC175Consumer' / path.with_suffix('.setup.json'))['importArts']
    inputs = {}
    for cell, proof in results.values():
        obj, = [geometry / f for group in setup[root_prefix + cell] for f in group if f.endswith('.olean')]
        hash_value = digest(obj)
        assert hash_value == proof['olean_sha256'], cell
        inputs[cell] = hash_value
    receipt = {'theorem': theorem, 'source_sha256': digest(source), 'olean_sha256': digest(olean),
               'axioms': ['propext', 'Classical.choice', 'Quot.sound'], 'actual_root_checks': inputs}
    (t / 'sc175-recovered-at-published-bars.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(f'Lean checked continuous coverage from {len(inputs)} original root objects', flush=True)


if __name__ == '__main__':
    ready()
    results = checked_inputs()
    path = Path(f'RecoveredBars{len(results)}.lean')
    source = geometry / 'SC175Consumer' / path
    if source.exists() and source.read_text() != body(results):
        raise RuntimeError(f'Existing checked window order differs at {source}')
    source.write_text(body(results))
    build('sc175-original-windows-recovered-at-published-bars', geometry, ['SC175Consumer.' + path.stem], 8)
    audit(path, results)
