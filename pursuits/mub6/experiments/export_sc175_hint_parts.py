"""Reproduce segmented Lean digit proofs from the published Fourier SC175 hint streams."""

import argparse
from fractions import Fraction
import itertools
from pathlib import Path
import re
import shutil
import subprocess
import sys

from export_seed0_native_hints import hint_boundaries


REVISION = "827b48379bf52fc0272654afe54f682f7eb77036"
NAMESPACE = "NoFourMUBs.KernelAtlas.X.SC175"
OPTIONS = """set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
HELPER = Path(__file__).resolve().parents[1] / "sources/no-four-mubs/sc175/PackedSteps.lean"


def released_words(source, a, b, split_text):
    """Read the original literal, including the release's multi-limb representation."""
    match = re.search(rf"^noncomputable def hs_{a}_{b} : List ℕ := unpackL (\d+) (\d+) (.+)$", source, re.M)
    if match is None:
        raise ValueError(f"missing original hint declaration for ({a}, {b})")
    width, count = int(match[1]), int(match[2])
    packed = int(re.search(r"0x([0-9a-f]+)", match[3])[1], 16)
    for limb, offset in re.findall(r"Nat\.shiftLeft 0x([0-9a-f]+) (\d+)", match[3]):
        packed |= int(limb, 16) << int(offset)
    if split_text(hex(packed)) != match[3] or packed >> (width * count):
        raise ValueError("packed integer differs from the original release literal")
    mask = (1 << width) - 1
    words = [(packed >> (width * i)) & mask for i in range(count)]
    return match[0], width, packed, words


def traversal_cuts(cd, stage, a, b, words):
    """Replay the published checker traversal to select suffix offsets for the Lean proof."""
    position = 0
    children = {}

    def visit(depth, nodes):
        nonlocal position
        rows = [cd['W0'], *(node[1] for node in nodes)]
        if stage.KB.reject(cd['par'], depth, [sum(col) for col in zip(*rows)]):
            return
        first = position
        hint = words[position]
        position += 1
        if hint % 4 in (1, 2):
            data = stage.SS.KT2.bin_data(cd['par'], cd['tc'], rows)
            if stage.KL2.tang2(cd['par'], cd['t2'], depth, hint, data):
                return
        if depth == 0:
            if hint % 4 != 3 or hint // 4 >= 408:
                raise ValueError(f"invalid terminal label at hint {first}")
            return
        offsets = [position]
        for child in itertools.product(*[(node[2], node[3]) for node in nodes]):
            visit(depth - 1, child)
            offsets.append(position)
        if position - first > 256:
            children[depth, first, position] = offsets

    cuts = [0]
    roots = cd['R5']
    for nodes in itertools.product([roots[0][a]], [roots[1][b]], *roots[2:]):
        visit(3, nodes)
        cuts.append(position)
    if position != len(words) or len(cuts) != 1729:
        raise ValueError("the original tree does not consume the published stream")
    return cuts, children


def traversal_boundaries(cd, stage, a, b, words):
    """Select exactly the suffixes needed by the proofs of the published tree branches."""
    cuts, children = traversal_cuts(cd, stage, a, b, words)
    return hint_boundaries(cuts, children, 257)


def digit_block(width, words, start, end):
    count = len(words)
    length = end - start
    if not 0 < length <= 256:
        raise ValueError(f"invalid digit block [{start}, {end})")
    low = sum(v << (width * i) for i, v in enumerate(words[start:end]))
    return f"""private noncomputable def d{start} : List Nat := {words[start:end]}
noncomputable def suffix{start} : List Nat := d{start} ++ suffix{end}
private noncomputable def low{start} : Nat := {hex(low)}
noncomputable def p{start} : Nat := low{start} + (2^{width})^{length} * p{end}
theorem ok{start} : unpackL {width} {count-start} p{start} = suffix{start} :=
  PackedSteps.concat (w := {width}) (n := {length}) (m := {count-end})
    (lo := low{start}) (hi := p{end}) (front := d{start}) (back := suffix{end})
    (by decide +kernel) (by decide +kernel) ok{end}

"""


def write_parts(root, a, b, decl, width, packed, words, offsets, split_text):
    cell = f"Cell{a:02}_{b:02}"
    parts = root / "HintParts" / cell
    parts.mkdir(parents=True, exist_ok=True)
    replay = f"Replay{a:02}_{b:02}"
    prefix = f"KernelAtlas.X.SC175.HintParts.{cell}"
    count = len(words)
    (parts / 'Base.lean').write_text(f"""import KernelAtlas.X.SC175.PackedSteps
import Lean.Elab.Command
import Lean.Util.CollectAxioms

{OPTIONS}local notation "ℕ" => Nat
namespace {NAMESPACE}
open NoFourMUBs.KernelAtlas
{decl}
namespace {replay}

noncomputable def p{count} : Nat := 0
noncomputable def suffix{count} : List Nat := []
theorem ok{count} : unpackL {width} 0 p{count} = suffix{count} := rfl

theorem lit{count} : p{count} = 0 := rfl
end {replay}
end {NAMESPACE}
""")
    previous = 'Base'
    descending = list(reversed(list(zip(offsets, offsets[1:]))))
    for index, offset in enumerate(range(0, len(descending), 32)):
        group = descending[offset:offset + 32]
        start = group[-1][0]
        high = group[0][1]
        name = f"Part{index:03}"
        rewrites = [f'p{i}' for i, _ in reversed(group)] + [f'lit{high}']
        checkpoint = split_text(hex(packed >> (width * start)))
        blocks = ''.join(digit_block(width, words, i, j) for i, j in group)
        (parts / (name + '.lean')).write_text(f"""import {prefix}.{previous}

{OPTIONS}namespace {NAMESPACE}.{replay}
open NoFourMUBs.KernelAtlas
{blocks}
theorem lit{start} : p{start} = {checkpoint} := by
  simp only [{', '.join(rewrites)}] <;> decide +kernel
end {NAMESPACE}.{replay}
""")
        previous = name
    (root / 'HintData').mkdir(exist_ok=True)
    (root / 'HintData' / (cell + '.lean')).write_text(f"""import {prefix}.{previous}
import Lean.Elab.Command
import Lean.Util.CollectAxioms

{OPTIONS}namespace {NAMESPACE}.{replay}
open NoFourMUBs.KernelAtlas

noncomputable def hints : List Nat := suffix0

theorem original : hs_{a}_{b} = hints :=
  (congrArg (unpackL {width} {count}) lit0.symm).trans ok0

#print axioms original
run_cmd do
  for ax in ← Lean.collectAxioms ``original do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
end {NAMESPACE}.{replay}
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('upstream', type=Path, help='Git checkout at the pinned NoFourMUBs revision')
    parser.add_argument('output', type=Path, help='new directory for the generated KernelAtlas tree')
    parser.add_argument('--cell', type=int, nargs=2, action='append', required=True, metavar=('A', 'B'))
    args = parser.parse_args()
    upstream = args.upstream.resolve()
    git = ['git', '-C', str(upstream)]
    if subprocess.check_output([*git, 'rev-parse', 'HEAD'], text=True).strip() != REVISION:
        raise ValueError('different NoFourMUBs revision')
    subprocess.run([*git, 'diff', '--exit-code', REVISION, '--', 'kernel_atlas/generators'], check=True)
    sys.path.insert(0, str(upstream / 'kernel_atlas/generators'))
    import x_stagec as stage
    data = stage.x_data(Fraction(175002, 1000000), Fraction(2501, 100000), Fraction(12606, 100000))
    cd = stage.SS.checker_data(data)
    root = args.output / 'KernelAtlas/X/SC175'
    root.mkdir(parents=True, exist_ok=False)
    shutil.copy2(HELPER, root / HELPER.name)
    for a, b in args.cell:
        if not (0 <= a < 12 and 0 <= b < 12):
            raise ValueError(f'cell outside published range: ({a}, {b})')
        path = f'kernel_atlas/lean/KernelAtlas/X/SC175/H2Slab{a:02}.lean'
        source = subprocess.check_output([*git, 'show', f'{REVISION}:{path}'], text=True)
        decl, width, packed, words = released_words(source, a, b, stage.kpack.split_text)
        offsets = traversal_boundaries(cd, stage, a, b, words)
        write_parts(root, a, b, decl, width, packed, words, offsets, stage.kpack.split_text)
        print(f'Cell{a:02}_{b:02}: {len(words)} published digits, {len(offsets)-1} certified block targets')


if __name__ == '__main__':
    main()
