"""Reduce the published Tao rejects to integer-tested column profiles by symmetry."""

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
import math
from pathlib import Path

PROFILE_SHA256 = "002dc661db3b196b0060f6ff634caf41e6d83f04b98827184c49add120a6ca1a"


def representatives(table):
    import numpy as np
    from integer_sieve import EXPONENTS, PI_UPPER, SCALE, replay

    keys = {m: set() for m in (6, 12, 24, 48, 96)}
    counts = {m: 0 for m in keys}

    def collect(m, col, boxes):
        # A third of a turn is integral in all five published subdivisions.
        digits = np.sort((boxes - (m//3)*EXPONENTS[:, col]) % m, axis=1)
        powers = np.array([m**j for j in reversed(range(5))], dtype=np.int64)
        direct = digits @ powers
        conjugate = (m - 1 - digits[:, ::-1]) @ powers
        keys[m].update(np.unique(np.minimum(direct, conjugate)).tolist())
        counts[m] += len(boxes)

    levels = replay(table, on_rejections=collect)
    result = []
    for row in levels:
        m = row['M']
        if counts[m] != row['tested'] - row['kept']:
            raise ValueError('not every rejected box has a representative')
        reps = []
        q = SCALE
        time = math.ceil(q * PI_UPPER / m)
        for code in sorted(keys[m]):
            digits = [code // m**j % m for j in reversed(range(5))]
            indices = [(2*b + 1)*(288//m) for b in digits]
            x = [table[k][0] for k in indices]
            y = [table[k][1] for k in indices]
            sx, sy = q + sum(x), sum(y)
            sq = sx*sx + sy*sy
            norm_up = math.isqrt(sq) + 1
            gradient = sum(abs(sx*b - sy*a) for a, b in zip(x, y))
            ε = Fraction(2, q)
            t = Fraction(time, q)
            allowance = 5*t + 5*ε
            score = Fraction(sq, q*q)
            low = Fraction(244948974, q) - allowance
            linear = score > (Fraction(244948975, q) + allowance)**2 or (low > 0 and score < low**2)
            quadratic = abs(score - 6) > (5*ε*(12+5*ε) + 2*t*(Fraction(gradient, q*q)+60*ε)
                                           + t*t*(25+5*(Fraction(norm_up, q)+5*ε)))
            if not (linear or quadratic) or sq > norm_up**2:
                raise ArithmeticError(f'bad canonical profile M={m} digits={digits}')
            reps.append([code, 0 if linear else 1, norm_up])
        result.append({'M': m, 'tested': row['tested'], 'rejected': counts[m], 'kept_sha256': row['sha256'],
                       'time_up': time, 'profiles': reps})
    return result


def lean_group(records, m, start, stop):
    level = next(item for item in records if item['M'] == m)
    profiles = level['profiles']
    if not 0 <= start < stop <= len(profiles):
        raise ValueError('invalid profile range')
    lines = ['module', '', 'public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells',
             'import Lean.Util.CollectAxioms', '', '@[expose] public section',
             'set_option autoImplicit false', 'set_option warningAsError true',
             'namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid', f'namespace Profiles{m}_{start}_{stop}', '']
    names = []
    for idx in range(start, stop):
        code, test, norm = profiles[idx]
        digits = [code // m**j % m for j in reversed(range(5))]
        indices = [(2*d + 1)*(288//m) for d in digits]
        ds = ', '.join(map(str, digits))
        ks = ', '.join(map(str, indices))
        name = f'cell{idx}'; names.append(name)
        side = 'inl' if test == 0 else 'inr'
        lines.extend([f'def {name} : QuadraticCell :=',
                      f"  ⟨{m}, ![{ds}], ![{ks}], {level['time_up']}/10^8, {norm}/10^8⟩",
                      f'theorem {name}_ok : {name}.linearCheck = true ∨ {name}.check = true :=',
                      f'  Or.{side} (by decide +kernel)', ''])
    groups = []
    for i in range(0, len(names), 12):
        chunk = names[i:i+12]
        g = f'part{i//12}'; groups.append(g)
        lines += [f'def {g} : List QuadraticCell := ['+', '.join(chunk)+']',
                  f'theorem {g}_ok (c : QuadraticCell) (h : c ∈ {g}) : c.linearCheck = true ∨ c.check = true := by',
                  f'  simp only [{g}, List.mem_cons, List.not_mem_nil, or_false] at h',
                  '  rcases h with '+' | '.join('rfl' for _ in chunk),
                  *[f'  · exact {s}_ok' for s in chunk], '']
    lines += ['def groups : List (List QuadraticCell) := ['+', '.join(groups)+']',
              'theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)',
              '    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :',
              '    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by',
              '  apply c.physical_either _ θ hθ', '  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h',
              '  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg',
              '  rcases hg with '+' | '.join('rfl' for _ in groups),
              *[f'  · exact {g}_ok c hc' for g in groups],
              'run_cmd', '  for ax in (← Lean.collectAxioms ``all_physical) do',
              '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do',
              '      throwError "unexpected axiom in the physical profile batch: {ax}"',
              f'end Profiles{m}_{start}_{stop}', 'end QatlibOpenQuestions.MUB6.TaoPhaseGrid', '']
    return '\n'.join(lines)


def export_batches(records, output, size):
    if size < 1:
        raise ValueError('batch size must be positive')
    output.mkdir(parents=True, exist_ok=True)
    prefix = 'QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles'
    manifest = []
    for entry in records:
        m = entry['M']
        count = len(entry['profiles'])
        chunks = []
        for lo in range(0, count, size):
            hi = min(lo+size, count)
            mod = f'Level{m}From{lo}'
            namespace = f'Profiles{m}_{lo}_{hi}'
            contents = lean_group(records, m, lo, hi)
            contents += f'\n#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.{namespace}.all_physical\n'
            (output/(mod+'.lean')).write_text(contents)
            chunks.append((mod, namespace))
            manifest.append({'module':prefix+'.'+mod,'level':m,'start':lo,'stop':hi,
                             'sha256':hashlib.sha256(contents.encode()).hexdigest()})
        lines = ['module', '', *[f'public import {prefix}.{mod}' for mod, _ in chunks],
                 'import Lean.Util.CollectAxioms', '', '@[expose] public section',
                 'set_option autoImplicit false', 'set_option warningAsError true',
                 'namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid', f'namespace AllProfiles{m}',
                 'def batches : List (List QuadraticCell) := [' +
                 ', '.join(ns+'.groups.flatten' for _, ns in chunks) + ']',
                 'theorem all_physical (c : QuadraticCell) (h : c ∈ batches.flatten) (θ : Fin 5 → ℝ)',
                 '    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :',
                 '    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by',
                 '  obtain ⟨b, hb, hc⟩ := List.mem_flatten.mp h',
                 '  simp only [batches, List.mem_cons, List.not_mem_nil, or_false] at hb',
                 '  rcases hb with '+' | '.join('rfl' for _ in chunks),
                 *[f'  · exact {ns}.all_physical c hc θ hθ' for _, ns in chunks],
                 '#print axioms all_physical',
                 'run_cmd', '  for ax in (← Lean.collectAxioms ``all_physical) do',
                 '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do',
                 '      throwError "unexpected axiom in the full Tao profile level: {ax}"',
                 f'end AllProfiles{m}', 'end QatlibOpenQuestions.MUB6.TaoPhaseGrid', '']
        filename = f'Level{m}.lean'
        (output/filename).write_text('\n'.join(lines))
    (output/'inputs.json').write_text(json.dumps(manifest, indent=2)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    replay_parser = sub.add_parser('replay')
    replay_parser.add_argument('output', type=Path)
    lean_parser = sub.add_parser('lean')
    lean_parser.add_argument('inputs', type=Path)
    lean_parser.add_argument('level', type=int)
    lean_parser.add_argument('start', type=int)
    lean_parser.add_argument('stop', type=int)
    lean_parser.add_argument('output', type=Path)
    batch = sub.add_parser('batches', help='generate independently buildable Lean modules and a level-wise conclusion')
    batch.add_argument('inputs', type=Path)
    batch.add_argument('output', type=Path)
    batch.add_argument('--size', type=int, default=384)
    a = parser.parse_args()
    if a.command == 'replay':
        from integer_sieve import phase_table
        records = representatives(phase_table()[0])
        raw = json.dumps(records, separators=(',', ':')).encode()
        a.output.write_bytes(gzip.compress(raw, mtime=0))
        print('profiles', [(r['M'], len(r['profiles'])) for r in records], 'json_sha256', hashlib.sha256(raw).hexdigest())
    else:
        raw = gzip.decompress(a.inputs.read_bytes())
        if hashlib.sha256(raw).hexdigest() != PROFILE_SHA256:
            raise ValueError('the supplied profiles differ from the fixed full replay')
        records = json.loads(raw)
        if a.command == 'lean':
            a.output.write_text(lean_group(records, a.level, a.start, a.stop))
        else:
            export_batches(records, a.output, a.size)
