"""Regenerate the 24 signed Fourier traces for the two sides of each original Group00 seed."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
from export_atlas_center_trig import D, pair, rounded, trace
from export_fourier_seed_enclosures import rational, vector


SEEDS = (2346, 2569, 2598, 2634)
SCALE = 2**16


def signed_modes():
    """Antisymmetrize permanent times determinant squared after removing the product of all entries."""
    perms = list(permutations(range(3)))
    signs = {p: (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)) for p in perms}
    coefficients = Counter()
    for perm, left, right in product(perms, repeat=3):
        mode = tuple(
            int(perm[i] == j) + int(left[i] == j) + int(right[i] == j) - 1
            for i in range(3) for j in range(3)
        )
        coefficients[mode] += signs[left] * signs[right]
    pairs = set(coefficients) | {tuple(-x for x in mode) for mode in coefficients}
    result = []
    for mode in sorted(pairs):
        opposite = tuple(-x for x in mode)
        weight = coefficients[mode] - coefficients[opposite]
        if mode > opposite and weight:
            if abs(weight) != 1:
                raise ValueError('unexpected Fourier coefficient')
            result.append(tuple(weight * x for x in mode))
    if len(result) != 24:
        raise ValueError('a side signature should have 24 sine terms')
    return result


def dyadic_endpoint(value):
    return Fraction(rounded(Fraction(value * SCALE, D)), SCALE)


def render(seed, row, modes, lower):
    kind = 'Lower' if lower else 'Right'
    side = str(lower).lower()
    witness = f'Group00.seed{seed}'
    scope = f'MUB6Joint.SideSigns.Seed{seed}{kind}'
    indices = [6 * (a + (3 if lower else 0)) + b + (0 if lower else 3)
               for a in range(3) for b in range(3)]
    phases = [decode_dyadic(row['P'][index]) for index in indices]
    words, sines, cosines = [], [], []
    for k, mode in enumerate(modes):
        argument = sum(x * a for x, a in zip(mode, phases))
        if lower:
            argument = -argument
        first, points = trace(argument)
        cosine, sine = points[-1]
        cosines.append(rational(dyadic_endpoint(cosine)))
        sines.append(rational(dyadic_endpoint(sine)))
        name = f'trace{k:02d}'
        words.extend([
            f'def {name} : QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Witness where',
            f'  angle := {rational(argument)}',
            f'  first := {pair(first)}',
            '  checkpoints := [' + ', '.join(map(pair, points)) + ']',
            f'  endpoint := {pair(points[-1])}',
            f'theorem {name}_checked : ({name}).check = true := by decide +kernel', '',
        ])
    lines = [
        'import MUB6Joint.SideSigns.Bounds',
        'import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00',
        'import Mathlib.Tactic.FinCases', 'import Lean.Util.CollectAxioms', '',
        'set_option autoImplicit false', 'set_option warningAsError true',
        'set_option maxRecDepth 32000', 'set_option maxHeartbeats 0',
        f'namespace {scope}', 'open QatlibOpenQuestions.MUB6.FourierSeedReuse',
        'open QatlibOpenQuestions.MUB6.SeedAtlas.Trig', '',
        'def sn : Fin 24 → ℚ := ' + vector(sines),
        'def cs : Fin 24 → ℚ := ' + vector(cosines), '', *words,
    ]
    for k in range(24):
        lines.append(f'theorem round{k:02d} : rounded trace{k:02d} (center {witness} {side} {k}) '
                     f'(sn {k}) (cs {k}) := by decide +kernel')
        if k % 4 == 3:
            lines.append('')
    checked = vector(f'⟨trace{k:02d}, trace{k:02d}_checked⟩' for k in range(24))
    lines.extend([
        'def traces : Fin 24 → Checked := ' + checked, '',
        f'private theorem binding (k : Fin 24) : rounded (traces k).val (center {witness} {side} k) '
        '(sn k) (cs k) := by', '  fin_cases k',
        *(f'  · exact round{k:02d}' for k in range(24)), '',
        f'private theorem widths : ∀ k, width {witness} {side} k ≤ 1 := by decide +kernel',
        f'private theorem positive : 1/20 < margin {witness} {side} sn cs := by decide +kernel', '',
        '/-- An actual enclosed Fourier tube has the specified sign throughout this side block. -/',
        f'theorem bound (x : Fin 13 → ℝ) (hx : ∀ j, |x j| ≤ (radius {witness} j : ℝ)) :',
        f'    (1:ℝ)/20 < ∑ k, Real.sin ((center {witness} {side} k : ℝ) + '
        f'∑ j, (slope {witness} {side} k j : ℝ)*x j) :=',
        '  sign_bound _ _ sn cs traces binding widths positive x hx', '',
        '#print axioms bound', 'run_cmd do', '  for ax in ← Lean.collectAxioms ``bound do',
        '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do',
        '      throwError "unexpected axiom {ax}"', '', f'end {scope}', '',
    ])
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--seed', type=int, choices=SEEDS, action='append')
    args = parser.parse_args()
    atlas = read_atlas()
    modes = signed_modes()
    args.output.mkdir(parents=True, exist_ok=True)
    for seed in args.seed or SEEDS:
        for lower in (False, True):
            file = args.output / f"Seed{seed}{'Lower' if lower else 'Right'}.lean"
            file.write_text(render(seed, atlas[seed], modes, lower))


if __name__ == '__main__':
    main()
