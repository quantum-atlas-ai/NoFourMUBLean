"""Verify and export the larger seed-0 graph obtained with the scalar support tests alone."""

import argparse
from fractions import Fraction
import hashlib
import math
from pathlib import Path

from check_seed0_first_order_pair import inputs, SCALE
from export_stagec_seed0_graph import bits, greedy_cover, saturation_cover, merge_classes, table


def build_graph(seed, phases):
    q = SCALE
    pi = 314159266  # upper bound on q*pi
    sqrt6 = math.isqrt(6*q*q)
    radii = [math.ceil(q*Fraction(n, d)) for _, n, d, _ in seed['labels']]
    digits = [[u//192**j % 192 for j in range(5)] for u, *_ in seed['labels']]
    size = len(digits)
    orth, cross = [0]*size, [0]*size
    for a in range(size):
        for b in range(a):
            z = [(q, 0)] + [phases[3*(v-u) % 576] for u,v in zip(digits[a],digits[b])]
            x = sum(t[0] for t in z)
            y = sum(t[1] for t in z)
            # Use the six-term uniform norm allowance of the formal checker.
            root = math.isqrt(x*x+y*y)
            low, high = max(0, root-12), root+13
            # In units q^2, |Im(conj(S)Q_j)-Im(conj(Sr)Qr_j)| <= 25*q.
            g2 = sum((abs(x*im-y*re)+25*q)**2 for re,im in z)
            grad = (math.isqrt(g2)+q)//q
            r = radii[a] + radii[b]
            direct = 2*pi*(sqrt6+1)*r
            linear_o = low*q*q <= direct
            linear_u = (low-(sqrt6+1))*q*q <= direct and (sqrt6-high)*q*q <= direct
            grad_term = pi*r*grad*q*q
            curvature = pi*pi*r*r
            if linear_o and low*low*q**3 <= 2*grad_term+2*curvature*high:
                orth[a] |= 1 << b
                orth[b] |= 1 << a
            gap = max(0, low*low-6*q*q, 6*q*q-high*high)
            if linear_u and gap*q**3 <= 4*grad_term+4*curvature*(6*q+high):
                cross[a] |= 1 << b
                cross[b] |= 1 << a
    # Reproduce the original contiguous NumPy bool-array digest, including its type and shape.
    digest = hashlib.sha1()
    for rows, expected in [(orth, seed['trace']['O']), (cross, seed['trace']['U'])]:
        if sum(x.bit_count() for x in rows) != 2*expected:
            raise ValueError("pre-joint edge count mismatch")
        digest.update(str(('|b1', (size, size))).encode())
        digest.update(bytes((row >> j) & 1 for row in rows for j in range(size)))
    if digest.hexdigest()[:16] != seed['trace']['edges_sha']:
        raise ValueError("pre-joint edge digest mismatch")
    return orth, cross


def peel(o, u):
    n = len(o)
    domain = (1 << n)-1
    levels, rank, scopes, covers = [], [-1]*n, [0]*n, [[] for _ in o]
    while domain:
        remaining = domain
        for v in bits(domain):
            local = u[v] & domain
            colors = greedy_cover(o, local)
            if len(colors) > 5:
                colors = saturation_cover(o, local)
            if len(colors) <= 5:
                rank[v], scopes[v], covers[v] = len(levels), local, colors or [0]
                remaining ^= 1 << v
        if remaining == domain:
            raise ValueError("some vertices survived all color rounds")
        levels.append(domain)
        domain = remaining
    if [x.bit_count() for x in levels] != [741,231,118,44]:
        raise ValueError("unexpected sequence of domains")
    templates, choices = merge_classes(o, scopes, covers)
    return levels, rank, templates, choices


def data(o, u, levels, ranks, masks, choices):
    width = max(1, (len(masks)-1).bit_length())
    packed = [sum(row[min(j,len(row)-1)] << (width*j) for j in range(5)) for row in choices]
    lines = ['module', '', 'public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover',
             '', '/-! Pre-joint seed-0 graph and its four rounds of five-color covers.',
             'oq_supports: mub6', '-/', '', '@[expose] public section',
             'namespace QatlibOpenQuestions.MUB6.Seed0Support', '',
             'def readRow (a : Array (Array Nat)) (n : Nat) := (a.getD (n/16) #[]).getD (n%16) 0', '']
    for name, rows in [('rawO',o),('rawU',u),('rawDomains',levels),('rawRanks',ranks),('rawMasks',masks),('rawChoices',packed)]:
        lines += [f'def {name} : Array (Array Nat) :=', table(rows), '']
    lines += [f'abbrev Masks := Fin {len(masks)}',
              'def orth (v : Fin 741) := readRow rawO v.val', 'def cross (v : Fin 741) := readRow rawU v.val',
              'def rank (v : Fin 741) : Fin 4 := Fin.ofNat 4 (readRow rawRanks v.val)',
              'def domain (k : Fin 4) := readRow rawDomains k.val',
              'def scope (v : Fin 741) := cross v &&& domain (rank v)',
              'def mask (t : Masks) := readRow rawMasks t.val',
              f'def choice (v : Fin 741) (j : Fin 5) : Masks := Fin.ofNat {len(masks)}',
              f'  ((readRow rawChoices v.val >>> ({width}*j.val)) % {1<<width})', '',
              'end QatlibOpenQuestions.MUB6.Seed0Support', '']
    return '\n'.join(lines)


def checks_source(count):
    lines = ['module', '', 'public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphLogic',
             '', '/-! Finite checks on the four seed-0 support domains.', 'oq_supports: mub6', '-/',
             '@[expose] public section', 'namespace QatlibOpenQuestions.MUB6.Seed0Support',
             'open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover',
             'set_option maxRecDepth 10000', 'set_option maxHeartbeats 1000000', '',
             'theorem covers_checked : checkRange 0 checkCover 741 = true := by decide +kernel',
             'theorem actual_domains : ∀ k : Fin 4, ∀ v : Fin 741, (domain k).testBit v.val = decide (k ≤ rank v) := by',
             '  decide +kernel', '']
    for pred, total, label, step in [('checkMask',count,'masks',12),('checkSym',741,'symmetry',12)]:
        wins = []
        for i in range(0,total,step):
            length = min(step,total-i)
            name = f'{label}{i}'
            lines += [f'private theorem {name} : checkRange {i} {pred} {length} = true := by decide +kernel']
            wins.append((i,length,name))
        def compose(seq):
            if len(seq)==1:
                return seq[0]
            a, n, ha = compose(seq[:len(seq)//2])
            _, m, hb = compose(seq[len(seq)//2:])
            return a, n+m, f'(checked_append {a} {pred} {n} {m} {ha} {hb})'
        _, _, term = compose(wins)
        lines += [f'theorem {label}_checked : checkRange 0 {pred} {total} = true :=', '  '+term, '']
    lines += ['end QatlibOpenQuestions.MUB6.Seed0Support', '']
    return '\n'.join(lines)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('--checks', type=Path)
    args = p.parse_args()
    source, phases = inputs()
    orth, cross = build_graph(source, phases)
    rounds, ranks, masks, choices = peel(orth, cross)
    args.output.write_text(data(orth, cross, rounds, ranks, masks, choices))
    if args.checks:
        args.checks.write_text(checks_source(len(masks)))
    print('vertices',len(orth),'O',sum(x.bit_count() for x in orth)//2,'U',sum(x.bit_count() for x in cross)//2,
          'domain_sizes',[x.bit_count() for x in rounds],'masks',len(masks),flush=True)
