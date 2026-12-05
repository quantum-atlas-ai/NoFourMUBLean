"""Replay the unchanged SC175 Fourier-centre operator certificate entry by entry."""

import argparse
import hashlib
import json
from pathlib import Path

from continue_proofs_dec03 import build, t


BASE = t / 'sc175-native-shared-geometry'
UPPER = t / 'sc175-upper-shared-geometry'
PREFIX = 'SC175Consumer.OperatorEntries'
SPACE = 'NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.EntryOperator'
ORIGINAL = 'SC175Consumer/PublishedOperator.lean'
OLD_SPACE = 'NoFourMUBs.KernelAtlas.X.SC175.ReplayWindows.SourceOperator'
THEOREM = 'theorem e0OK_ : e0OK tabN e0q = true := by decide +kernel'
ENTRY = """  decide (tb.ep j i = cisRound (-tb.pq j i) tb.nT tb.p) &&
    decide (|(-tb.pq j i)| / (tb.nT + 1) ≤ 1 / 2) &&
    decide (cisRem (-tb.pq j i) tb.nT + 1 / 2 ^ tb.p ≤ tb.epsP)"""


def sha(data):
    return hashlib.sha256(data).hexdigest()


def put(path, source):
    raw = source.encode()
    if path.exists():
        assert path.read_bytes() == raw, path
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)


def layout(original):
    before, after = original.split(THEOREM)
    assert before.count(OLD_SPACE) == after.count(OLD_SPACE) == 1
    data = before.replace(OLD_SPACE, SPACE) + (
        '/-- The original Taylor equality and remainder bound for one centre entry. -/\n'
        'noncomputable def entry (tb : Tab) (j i : I6) : Bool :=\n' + ENTRY +
        f'\n\nend {SPACE}\n')
    assert 'theorem source_op ' in after and 'theorem' not in before
    yield 'Data', data

    def index(position):
        names = ('inl', 'inr')
        return f'(.{names[position // 3]} {position % 3})'

    names = []
    for j in range(6):
        for i in range(6):
            short = f'Entry{j}{i}'
            name = f'entry{j}{i}'
            names.append(name)
            yield short, f"""import {PREFIX}.Data
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace {SPACE}

/-- The published Taylor enclosure at row {j}, column {i}. -/
theorem {name} : entry tabN {index(j)} {index(i)} = true := by
  decide +kernel

end {SPACE}
"""

    imports = ''.join(f'import {PREFIX}.Entry{number:02d}\n'
                      for number in range(56) if number % 10 < 6)
    core = f"""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace {SPACE}
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Assemble all 36 entry enclosures in the original Taylor grid check. -/
theorem grid : epB tabN = true := by
  change allI6 (fun j => allI6 (entry tabN j)) = true
  simp only [allI6,
    {', '.join(names[:12])},
    {', '.join(names[12:24])},
    {', '.join(names[24:])}, Bool.and_self]

/-- The original centre residual test, with its original error budget. -/
theorem e0OK_ : e0OK tabN e0q = true := by
  unfold e0OK
  rw [grid]
  decide +kernel
"""
    yield 'Whole', imports + '\n' + core + after.replace(OLD_SPACE, SPACE)


def generate(project):
    base = BASE / ORIGINAL
    original = base.read_text()
    assert base.read_bytes() == (UPPER / ORIGINAL).read_bytes()
    data = {}
    for suffix, source in layout(original):
        path = Path(*PREFIX.split('.')) / f'{suffix}.lean'
        put(project / path, source)
        data[str(path)] = sha(source.encode())
    assert len(data) == 38
    put(t / 'sc175-operator-entry-inputs.json', json.dumps({
        'original_sha256': sha(original.encode()),
        'source_modules': data,
    }, indent=2) + '\n')
    print('Rendered 36 original Taylor checks and unchanged source_op statement.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--smoke', action='store_true')
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    generate(BASE)
    if args.smoke or args.full:
        build('sc175-operator-original-entries-smoke', BASE,
              [PREFIX + '.Entry00', PREFIX + '.Entry15'], 4)
    if args.full:
        build('sc175-operator-original-36-entries', BASE, [PREFIX + '.Whole'], 6)
