"""Check a relaxed SC175 graph on the same 408 released physical labels."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import re
import shutil
import sys
import time

from continue_proofs_dec03 import build, t

NEW = t.parent / 'mub6-fourier-sc175-20261204'
UPSTREAM = t.parent / 'mub6-intake-20261201/no-four'
sys.path.insert(0, str(NEW / 'pursuits/mub6/experiments'))
from export_sc175_color_cover import RELEASE, lean_table, release_graph
from export_stagec_seed0_graph import bits, merge_classes

PROJECT = t / 'sc175-relaxed-color-qa'
REFERENCE = NEW / 'pursuits/mub6/sources/no-four-mubs/sc175/color'
MODULE = 'KernelAtlas.X.SC175.ColorRelaxation'
NAMESPACE = 'NoFourMUBs.' + MODULE
ROOT = PROJECT / Path(*MODULE.split('.'))
HEAD = f"""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NAMESPACE}
"""
TAIL = f'end {NAMESPACE}\n'


def put(path, text):
    if path.is_file():
        assert path.read_text() == text, path
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


def table_values(candidate, key):
    return [int(x, 16) for x in candidate[key]]


def assembly(groups):
    if len(groups) == 1:
        name, start, size = groups[0]
        return start, size, f'(fromRows check{name})'
    half = len(groups) // 2
    lo, a, first = assembly(groups[:half])
    mid, b, second = assembly(groups[half:])
    assert lo + a == mid
    return lo, a + b, f'(appendRows {lo} {a} {b} {first} {second})'


def rewrite(text):
    return text.replace('ColorCertificate', 'ColorRelaxation')


def configure():
    raw = (t / 'sc175-relaxed-edge-layout.json').read_bytes()
    candidate = json.loads(raw)
    rank = candidate['rank']
    domains = table_values(candidate, 'domain')
    orth = table_values(candidate, 'orth')
    cross = table_values(candidate, 'cross')
    colors = [[int(x, 16) for x in group] for group in candidate['covers']]
    original, released_orth, released_cross = release_graph(UPSTREAM)
    assert len(rank) == len(colors) == len(orth) == len(cross) == 408
    assert all(len(c) == 5 for c in colors)
    assert domains == [sum(1 << j for j, r in enumerate(rank) if k <= r) for k in range(6)]
    for graph, before in ((orth, released_orth), (cross, released_cross)):
        assert all(old & ~new == 0 for old, new in zip(before, graph, strict=True))
        assert all(graph[j] >> i & 1 for i, row in enumerate(graph) for j in bits(row))
    scope = [cross[i] & domains[rank[i]] for i in range(408)]
    masks, groups = merge_classes(orth, scope, colors)
    choices = list(itertools.chain.from_iterable(groups))
    assert len(choices) == 5 * 408
    tables = [('orth', orth), ('cross', cross), ('rankValue', rank), ('domain', domains),
              ('mask', masks), ('choiceIndex', choices)]
    put(ROOT / 'Data.lean', HEAD + ''.join(lean_table(name, values) for name, values in tables)
        + f'def maskCount : Nat := {len(masks)}\n' + TAIL)
    for name in ('Checks', 'Pigeon'):
        put(ROOT / f'{name}.lean', rewrite((REFERENCE / f'{name}.lean').read_text()))

    proofs = []
    for family, check, count, stride in [('Masks', 'maskRow', len(masks), 8),
                                          ('Sym', 'symRow', 408, 8),
                                          ('Covers', 'subsetCheck', 408, 64),
                                          ('Domains', 'domainRow', 6, 2)]:
        leaves = []
        for start in range(0, count, stride):
            size = min(stride, count - start)
            name = f'{family}{start:04}'
            leaves.append((name, start, size))
            put(ROOT / f'{name}.lean', f'import {MODULE}.Checks\n\n' + HEAD +
                f'theorem check{name} : rowsPass {check} {start} {size} = true := by decide +kernel\n' + TAIL)
        proofs.append((family, check, assembly(leaves), tuple(n for n, _, _ in leaves)))

    whole = rewrite((REFERENCE / 'Whole.lean').read_text())
    imports = ''.join(f'import {MODULE}.{leaf}\n' for _, _, _, leaves in proofs for leaf in leaves)
    whole = imports + whole[whole.index('import Lean.Elab.Command'):]
    begin = whole.index('private theorem allMasks')
    end = whole.index('theorem independent', begin)
    methods = []
    for family, check, (lo, count, tree), _ in proofs:
        assert lo == 0
        methods.append(f'''private theorem all{family} (j : Nat) (hj : j < {count}) : {check} j = true := by
  simpa only [Nat.zero_add] using {tree} j hj
''')
    whole = whole[:begin] + '\n'.join(methods) + '\n' + whole[end:]
    put(ROOT / 'Whole.lean', whole)

    pair = rewrite((REFERENCE / 'Six.lean').read_text())
    pair = pair.replace(f'import {MODULE}.SourceRows\n', '')
    doc = pair.index('/-- The actual 408 released bit rows')
    suffix = pair.index('  have raise', doc)
    pair = pair[:doc] + '''/-- The relaxed graph on the original 408 labels excludes two compatible six-cliques. -/
theorem no_two_six : ¬ ∃ A B : Fin 6 → Fin 408,
    (∀ i j, i ≠ j → (orth (A i)).testBit (A j) = true) ∧
    (∀ i j, i ≠ j → (orth (B i)).testBit (B j) = true) ∧
    ∀ i j, (cross (A i)).testBit (B j) = true := by
  rintro ⟨A, B, orthA, orthB, ab⟩
''' + pair[suffix:]
    put(ROOT / 'Six.lean', pair)
    put(PROJECT / 'lean-toolchain', (NEW / 'lean-toolchain').read_text())
    put(PROJECT / 'lakefile.toml', 'name = "Mub6RelaxedColorReplay"\n[[lean_lib]]\nname = "KernelAtlas"\n')
    lock = json.loads((t / 'sc175-color-proof/lake-manifest.json').read_bytes())
    assert lock['packages'] == []
    lock['name'] = 'Mub6RelaxedColorReplay'
    put(PROJECT / 'lake-manifest.json', json.dumps(lock, indent=2)+'\n')
    manifest={'published_commit':RELEASE,'published_rows_sha256':hashlib.sha256(original).hexdigest(),
              'relaxed_graph_sha256':hashlib.sha256(raw).hexdigest(),'labels':408,'colors':len(masks),
              'joint_tests_before':sum(x['published_joint'] for x in candidate['summary'].values())//2,
              'joint_tests_after':sum(x['relaxed_joint_ordered'] for x in candidate['summary'].values())//2}
    files = sorted(ROOT.glob('*.lean'))
    manifest['sources']={str(p.relative_to(PROJECT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    put(PROJECT/'source-bindings.json',json.dumps(manifest,indent=2)+'\n')
    print(len(files),'modules on the same labels,',
          manifest['joint_tests_before']-manifest['joint_tests_after'],'fewer joint tests in the candidate.',flush=True)


def wait_for_priority_lease():
    log = t / 'sc175-ordered-stage-with-shared-arithmetic.log'
    while not (log.is_file() and ('Running as unit:' in log.read_text() or log.with_suffix('.exit').is_file())):
        time.sleep(15)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run',action='store_true')
    args=parser.parse_args()
    configure()
    if args.run:
        wait_for_priority_lease()
        build('sc175-relaxed-color-graph-check', PROJECT, [MODULE + '.Six'], 4)
