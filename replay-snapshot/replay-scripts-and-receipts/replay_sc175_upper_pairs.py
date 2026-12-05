"""Replay one orientation of each released SC175 edge with the original hints."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import tomllib

from continue_proofs_dec03 import build, done, env, t


REPO = t.parent / 'mub6-fourier-sc175-20261204'
sys.path.insert(0, str(REPO / 'pursuits/mub6/experiments'))
from export_sc175_pair_checks import LABELS, join_proofs, lean_file, search_tree


ROOT = Path('KernelAtlas/X/SC175/UpperPairs')
MODULE = '.'.join(ROOT.parts)
DEST = t / 'sc175-upper-arithmetic-replay'
PURE = t / 'sc175-pure-edge-arithmetic'
LIGHT = t / 'sc175-light-qa'
UPPER_GEOM = t / 'sc175-upper-geometry'
HINTS = t / 'sc175-pair-hints'
NAMESPACE = 'NoFourMUBs.KernelAtlas.X.SC175.UpperPairs'
FULL = 'fourier-source-group00-direct-exclusion'


def module_text(imports, body):
    return lean_file(imports, body).replace(
        'namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges', 'namespace ' + NAMESPACE).replace(
        'end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges', 'end ' + NAMESPACE)


def write(path, content):
    if path.is_file():
        assert path.read_text() == content, path
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)


def stage_ordered_rows():
    reusable = REPO / 'pursuits/mub6/sources/no-four-mubs/sc175/SparseEdgeChecks.lean'
    text = reusable.read_text()
    body = text[text.index('/-- The witnesses and kernel check'):text.rindex('end NoFourMUBs.')]
    old = 'valid : allNat 408 (checkPair i orth unbiased) = true'
    assert body.count(old) == 1
    body = body.replace(old, 'valid : allNat (408 - i) (fun d => checkPair i orth unbiased (i + d)) = true')
    head = '''/-- Check the released pair in ascending order against the published bit rows and multipliers. -/
noncomputable def checkPair (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 i j (o j) (u j)

'''
    tail = '''/-- Every ordered pair of labels has the original physical witnesses. -/
theorem ordered_of_rows (rows : Rows 0 408) (b d : Fin labs2.length) (order : b ≤ d) :
    ∃ o u : Nat, decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 b d o u = true := by
  have len : labs2.length = 408 := by decide +kernel
  have bi : b.val < 408 := by simpa only [len] using b.isLt
  have di : d.val < 408 := by simpa only [len] using d.isLt
  have bd : b.val ≤ d.val := order
  obtain ⟨row⟩ := rows b.val (Nat.zero_le _) bi
  have within : d.val - b.val < 408 - b.val := by omega
  have valid := allNat_spec row.valid (d.val - b.val) within
  rw [show b.val + (d.val - b.val) = d.val by omega] at valid
  exact ⟨row.orth d, row.unbiased d, valid⟩

#print axioms ordered_of_rows
run_cmd do
  for ax in ← Lean.collectAxioms ``ordered_of_rows do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
'''
    imports = [MODULE + '.Decision', 'KernelAtlas.SC175Replay.EdgeTables',
               'KernelAtlas.X.SC175.RowValues', 'Lean.Util.CollectAxioms']
    write(DEST / ROOT / 'OrderedRows.lean', module_text(imports, head + body + tail))


def row_proof(i, orth, unbiased):
    size = LABELS-i
    chunks = [(lo, min(16, size-lo)) for lo in range(0, size, 16)]
    ranges = '[' + ', '.join(f'({lo}, {length})' for lo, length in chunks) + ']'
    o_arg = 'j' if orth else '_'
    u_arg = 'j' if unbiased else '_'
    proofs = '\n\n'.join(
        f'private theorem window{lo} : allNat {length} '
        f'(fun d => checkPair {i} orth unbiased ({i} + ({lo} + d))) = true :=\n'
        '  by decide +kernel' for lo, length in chunks
    )
    case_split = ' | '.join('rfl' for _ in chunks)
    cases = '\n'.join(f'  · exact window{lo}' for lo, _ in chunks)
    return f'''namespace Row{i:03d}
private def orth ({o_arg} : Nat) : Nat := {search_tree(sorted(orth.items()))}
private def unbiased ({u_arg} : Nat) : Nat := {search_tree(sorted(unbiased.items()))}

{proofs}

/-- The ascending pairs beginning at label {i} pass both released edge tests. -/
theorem checked : Rows {i} {i+1} := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges {ranges} (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with {case_split}
{cases}
end Row{i:03d}
'''


def stage():
    symmetry_build = t / 'sc175-physical-reverse-labels.log'
    assert done('sc175-physical-reverse-labels')
    assert "'NoFourMUBs.StageC.OrderedPairs.directions' depends on axioms: [propext, Classical.choice, Quot.sound]" in symmetry_build.read_text()
    exact = (UPPER_GEOM / 'Decision.lean').read_text()
    narrowed = exact.replace('open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas',
                             'open NoFourMUBs.KernelAtlas')
    assert narrowed != exact and narrowed.partition('noncomputable def decision')[2] == exact.partition('noncomputable def decision')[2]
    write(DEST / ROOT / 'Decision.lean', narrowed)
    stage_ordered_rows()
    digests = json.loads((HINTS / 'source.json').read_text())['tables']
    tables = []
    for key in ('HOr', 'HUr'):
        data = (HINTS / f'{key}.json').read_bytes()
        assert hashlib.sha256(data).hexdigest() == digests[key]['sparse_sha256']
        rows = json.loads(data)
        assert len(rows) == LABELS
        tables.append([{j: word for j, word in row if i <= j} for i, row in enumerate(rows)])
    orth, unbiased = tables
    count = sum(LABELS - i for i in range(LABELS))
    assert count == 83436
    for i in range(LABELS):
        name = f'Row{i:03d}'
        write(DEST / ROOT / 'Rows' / (name + '.lean'),
              module_text([MODULE + '.OrderedRows'], row_proof(i, orth[i], unbiased[i])))
    blocks = []
    for lo in range(0, LABELS, 24):
        hi = min(lo+24, LABELS)
        roots = [f'Row{i:03d}' for i in range(lo, hi)]
        name = f'Block{lo:03d}'
        blocks.append(name)
        body = f'''/-- This block contains all ascending pairs with first label in [{lo}, {hi}). -/
theorem {name}.checked : Rows {lo} {hi} :=
  {join_proofs([r + '.checked' for r in roots])}
'''
        write(DEST / ROOT / 'Rows' / (name + '.lean'),
              module_text([MODULE + '.Rows.' + r for r in roots], body))
    final = f'''/-- Physical witnesses for all {count} ascending pairs of released labels. -/
theorem edges_checked (b d : Fin labs2.length) (order : b ≤ d) :
    ∃ o u : Nat, decision tab cfg pq t2cfg tq2 labs2 oR2 uR2 b d o u = true :=
  ordered_of_rows {join_proofs([r + '.checked' for r in blocks])} b d order

#print axioms edges_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``edges_checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
'''
    write(DEST / ROOT / 'Rows/All.lean',
          module_text([*(MODULE + '.Rows.' + block for block in blocks), 'Lean.Util.CollectAxioms'], final))
    print(count, 'ascending pairs, original multipliers:', *(sum(map(len, tab)) for tab in tables), flush=True)
    return blocks


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def scoped_config():
    """Reuse the same light arithmetic owner as the continuous construction."""
    light_root = LIGHT / 'KernelAtlas/SC175Replay'
    modules = sorted({f'KernelAtlas.SC175Replay.{f.stem}' for f in light_root.glob('*.lean')}
                     | {'KernelAtlas.SC175Replay.AllRootChecks'})
    names = ('"KernelAtlas.SC175Replay"', '"KernelAtlas.SC175Replay.*"')
    light_cfg = (LIGHT / 'sc175-owned.toml').read_text()
    for name in names:
        assert light_cfg.count(name) == 1
        light_cfg = light_cfg.replace(name, ', '.join(map(json.dumps, modules)))
    assert 'KernelAtlas.SC175Replay.EdgeBase' not in modules
    return light_cfg


def hand_off():
    archive = t / 'sc175-edge-owner-handoff'
    archive.mkdir(exist_ok=True)
    light_config = LIGHT / 'sc175-shared-core.toml'
    write(light_config, scoped_config())

    config = PURE / 'lakefile.toml'
    manifest = PURE / 'lake-manifest.json'
    source_config, source_manifest = (f.read_text() for f in (config, manifest))
    entries = json.loads(source_manifest)['packages']
    if existing := [p for p in entries if p['name'] == 'Mub6LightReplay']:
        assert len(existing) == 1 and existing[0]['configFile'] == light_config.name
        assert all(not (PURE / 'KernelAtlas/SC175Replay' / (name + '.lean')).exists()
                   for name in ('Data', 'Numerics'))
        return
    write(archive / 'arithmetic-lakefile.original.toml', source_config)
    write(archive / 'arithmetic-lake-manifest.original.json', source_manifest)
    shared = {}
    for module in ('Data', 'Numerics'):
        path = Path('KernelAtlas/SC175Replay') / (module + '.lean')
        old, current = PURE / path, LIGHT / path
        assert old.read_bytes() == current.read_bytes()
        old_obj = PURE / '.lake/build/lib/lean' / path.with_suffix('.olean')
        new_obj = LIGHT / '.lake/build/lib/lean' / path.with_suffix('.olean')
        shared[module] = {'source': sha(old), 'isolated_olean': sha(old_obj), 'shared_olean': sha(new_obj)}
        write(archive / path.name, old.read_text())
    write(archive / 'declaration-owner.json', json.dumps(shared, indent=2) + '\n')

    bounds = [
        'KernelAtlas.SC175Replay.EdgeBase', 'KernelAtlas.SC175Replay.EdgeTables',
        'KernelAtlas.Joint2K', 'KernelAtlas.X.SC175.RowValues',
        'KernelAtlas.X.SC175.SparseEdgeChecks', 'KernelAtlas.X.SC175.PhysicalRows',
        MODULE + '.Decision', MODULE + '.OrderedRows', MODULE + '.Rows',
    ]
    globs = [name + '.*' if name.endswith(('.PhysicalRows', '.Rows')) else name for name in bounds]
    marker = '\n[[lean_lib]]\nname = "KernelAtlas"'
    assert source_config.rstrip().endswith(marker)
    updated = source_config.replace(marker, '''
[[require]]
name = "Mub6LightReplay"
path = "../sc175-light-qa"
''' + marker).rstrip() + '\nroots = ' + json.dumps(bounds) + '\nglobs = ' + json.dumps(globs) + '\n'
    new_manifest = json.loads(source_manifest)
    assert not any(p['type'] == 'path' for p in new_manifest['packages'])
    new_manifest['packages'].append({
        'type': 'path', 'name': 'Mub6LightReplay', 'scope': '', 'dir': '../sc175-light-qa',
        'inherited': False, 'configFile': light_config.name, 'manifestFile': 'lake-manifest.json',
    })
    assert tomllib.loads(updated)['lean_lib'][0]['roots'] == bounds
    for module in shared:
        old = PURE / 'KernelAtlas/SC175Replay' / (module + '.lean')
        # Keep the exact isolated source separately from Lake's module search roots.
        old.rename(archive / (module + '.isolated.lean'))
    config.write_text(updated)
    manifest.write_text(json.dumps(new_manifest, indent=2) + '\n')


def confirm_shared_core():
    module = '.lake/build/ir/KernelAtlas/X/SC175/UpperPairs/OrderedRows.setup.json'
    imports = json.loads((PURE / module).read_text())['importArts']
    for name in ('Data', 'Numerics'):
        key = 'KernelAtlas.SC175Replay.' + name
        actual, = [PURE / f for group in imports[key] for f in group if f.endswith('.olean')]
        expected = LIGHT / '.lake/build/lib/lean/KernelAtlas/SC175Replay' / (name + '.olean')
        assert sha(actual) == sha(expected), name
    print('Ordered edge proofs share the exact audited core consumed by the continuous cover.', flush=True)


def stage_admitted():
    log = t / 'sc175-ordered-stage-with-shared-arithmetic.log'
    marker = log.with_suffix('.exit')
    if marker.is_file() and marker.stat().st_mtime_ns >= log.stat().st_mtime_ns:
        return True
    if not log.is_file():
        return False
    scope = re.search(r'^Running as unit: (qatlib-lean-build-[\w-]+\.scope);', log.read_text(), re.M)
    if scope is None:
        return False
    status = subprocess.run(['systemctl', '--user', 'is-active', '--quiet', scope[1]], env=env)
    return status.returncode == 0


def run(blocks):
    while not done('sc175-pure-first-joint-pair'):
        if done(FULL):
            return
        time.sleep(30)
    stored = t / 'sc175-edge-isolated-sample-00-297/Pair0297.olean'
    actual = PURE / '.lake/build/lib/lean/KernelAtlas/X/SC175/PhysicalRows/Pair0297.olean'
    assert sha(stored) == sha(actual)
    for source in (DEST / ROOT).rglob('*.lean'):
        write(PURE / source.relative_to(DEST), source.read_text())
    hand_off()
    build('sc175-upper-physical-ends', PURE,
          [MODULE + '.Rows.Row000', MODULE + '.Rows.Row407'], 4)
    confirm_shared_core()
    # Once geometry holds its slot, the independent numerical rows can use any spare slot.
    while not stage_admitted():
        if done(FULL):
            return
        time.sleep(20)
    for block in blocks:
        if done(FULL):
            return
        build('sc175-original-upper-' + block, PURE, [MODULE + '.Rows.' + block], 4)
    build('sc175-original-upper-all', PURE, [MODULE + '.Rows.All'], 4)


if __name__ == '__main__':
    plan = stage()
    if '--run' in sys.argv:
        run(plan)
