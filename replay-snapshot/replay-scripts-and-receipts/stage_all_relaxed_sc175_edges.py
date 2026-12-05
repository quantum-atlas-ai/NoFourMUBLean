"""Stage a physical replay of the relaxed graph without changing the four-enclosure goal."""
from pathlib import Path
import hashlib
import json
import re

from continue_proofs_dec03 import t
from replay_sc175_upper_pairs import LABELS, PURE, HINTS, join_proofs, module_text, row_proof
from stage_relaxed_sc175_physical_sample import AREA, MODULE, NAMESPACE

OUT = t / 'sc175-relaxed-physical-rows-sources'
REFERENCE = t / 'sc175-upper-join-sources'
ORIGINAL = 'KernelAtlas.X.SC175.UpperPairs'


def put(path, text):
    file = OUT / path
    if file.exists():
        assert file.read_text() == text, file
    else:
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)


def lean(imports, statement):
    result = module_text(imports, statement)
    return result.replace('namespace NoFourMUBs.' + ORIGINAL, 'namespace ' + NAMESPACE).replace(
        'end NoFourMUBs.' + ORIGINAL, 'end ' + NAMESPACE)


def generate():
    data = json.loads((t / 'sc175-relaxed-edge-layout.json').read_bytes())
    published = json.loads((HINTS / 'source.json').read_bytes())['tables']
    active_hints = []
    for name, table in (('HOr', 'orth'), ('HUr', 'cross')):
        source = (HINTS / (name + '.json')).read_bytes()
        assert hashlib.sha256(source).hexdigest() == published[name]['sparse_sha256']
        graph = [int(row, 16) for row in data[table]]
        hints = json.loads(source)
        assert len(graph) == len(hints) == LABELS == 408
        keep = [{j: witness for j, witness in row if i <= j and not (graph[i] >> j & 1)}
                for i, row in enumerate(hints)]
        total = sum(map(len, keep))
        assert total == data['summary'][table[0].upper() if table == 'orth' else 'U']['relaxed_joint_ordered'] // 2
        active_hints.append(keep)

    hdr = (PURE / Path(*ORIGINAL.split('.')) / 'OrderedRows.lean').read_text()
    hdr = hdr.replace('import KernelAtlas.X.SC175.RowValues', f'import {MODULE}.Data')
    hdr = hdr.replace('namespace NoFourMUBs.' + ORIGINAL, 'namespace ' + NAMESPACE)
    hdr = hdr.replace('end NoFourMUBs.' + ORIGINAL, 'end ' + NAMESPACE)
    hdr = hdr.replace('decision tab cfg pq t2cfg tq2 labs2 oR2 uR2',
                      'UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross')
    assert 'labs2 oR2 uR2' not in hdr and '.UpperPairs.Decision' in hdr
    put(AREA / 'OrderedRows.lean', hdr)

    for i, (o, u) in enumerate(zip(*active_hints, strict=True)):
        name = f'Row{i:03}'
        code = row_proof(i, o, u).replace('both released edge tests', 'both physical edge checks for the relaxed graph')
        put(AREA / 'Rows' / (name + '.lean'), lean([MODULE + '.OrderedRows'], code))

    blocks = []
    for lo in range(0, LABELS, 24):
        hi = min(lo + 24, LABELS)
        name = f'Block{lo:03}'
        rows = [f'Row{i:03}' for i in range(lo, hi)]
        blocks.append(name)
        code = f'''/-- Physical checks for the relaxed graph at these first label indices. -/
theorem {name}.checked : Rows {lo} {hi} :=
  {join_proofs([row + '.checked' for row in rows])}
'''
        put(AREA / 'Rows' / (name + '.lean'), lean([MODULE + '.Rows.' + row for row in rows], code))

    final = f'''/-- Every ascending pair of the original 408 labels has the relaxed-graph physical witnesses. -/
theorem edges_checked (b d : Fin labs2.length) (order : b ≤ d) :
    ∃ o u : Nat, UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross b d o u = true :=
  ordered_of_rows {join_proofs([block + '.checked' for block in blocks])} b d order

#print axioms edges_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``edges_checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
'''
    put(AREA / 'Rows/All.lean', lean([*(MODULE + '.Rows.' + block for block in blocks),
                                   'Lean.Util.CollectAxioms'], final))

    adapter = (REFERENCE / 'SC175Consumer/StageUpper.lean').read_text()
    adapter = adapter.replace('import ' + ORIGINAL + '.Rows.All', 'import ' + MODULE + '.Rows.All')
    adapter = adapter.replace('import KernelAtlas.X.SC175.ColorCertificate.Released', 'import ' + MODULE + '.NoTwoStage')
    adapter = adapter.replace('namespace NoFourMUBs.' + ORIGINAL, 'namespace ' + NAMESPACE)
    adapter = adapter.replace('end NoFourMUBs.' + ORIGINAL, 'end ' + NAMESPACE)
    adapter = adapter.replace('exact stage_from_ordered', 'exact UpperPairs.stage_from_ordered')
    adapter = adapter.replace('ColorCertificate.noTwoReleased', 'noTwoRelax')
    put(Path('SC175Consumer/StageRelaxed.lean'), adapter)
    source = Path('MUB6Joint/Mixed/FourPlacedExclusion.lean')
    old = (REFERENCE / source).read_text()
    candidate = (old.replace('import SC175Consumer.StageUpper', 'import SC175Consumer.StageRelaxed')
                .replace('NoFourMUBs.' + ORIGINAL + '.stage_at_bars', NAMESPACE + '.stage_at_bars'))
    parse = lambda text: re.search(r'theorem four_exclude .*? :=\n', text, re.S)[0]
    assert old != candidate and parse(old) == parse(candidate)
    put(source, candidate)
    proof = {str(f.relative_to(OUT)): hashlib.sha256(f.read_bytes()).hexdigest()
             for f in sorted(OUT.rglob('*.lean'))}
    manifest = {'label_count': LABELS, 'original_pair_count': LABELS*(LABELS+1)//2,
                'joint_witness_counts': [sum(map(len, rows)) for rows in active_hints], 'sources': proof}
    put(Path('source-bindings.json'), json.dumps(manifest,indent=2)+'\n')
    print(len(proof), 'source modules for the original 408 labels and unchanged four-ball proposition.',flush=True)


if __name__ == '__main__':
    generate()
