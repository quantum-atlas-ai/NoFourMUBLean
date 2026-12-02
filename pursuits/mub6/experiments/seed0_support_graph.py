"""Verify and export the larger seed-0 graph obtained with the scalar support tests alone."""

import argparse
from fractions import Fraction
import hashlib
import math
from pathlib import Path

from check_seed0_first_order_pair import inputs, SCALE
from export_stagec_seed0_graph import bits, greedy_cover, saturation_cover, merge_classes, table


def pair_witness(a, b, radii, digits, phases):
    """Bounds in units 1/SCALE, exactly as consumed by StageCDiscreteSupport."""
    q = SCALE
    indices = [0] + [3*(v-u) % 576 for u,v in zip(digits[a],digits[b])]
    z = [phases[k] for k in indices]
    x = sum(t[0] for t in z)
    y = sum(t[1] for t in z)
    score = x*x+y*y
    floor = math.isqrt(score)
    low, high = max(0,floor-12), floor+13
    # A common bound for the six Im(conj(S)Q_j) rounding errors is 25/q.
    gradient_sq = sum((abs(x*im-y*re)+25*q)**2 for re,im in z)
    grad = (math.isqrt(gradient_sq)+q)//q
    angle = (2*314159266*(radii[a]+radii[b])+q-1)//q
    if ((low != 0 and (low+12)**2 > score) or score > (high-12)**2 or gradient_sq > (grad*q)**2):
        raise ArithmeticError("bad outward centre or gradient bound")
    return low,high,grad,angle


def rejected(bounds):
    q = SCALE
    low,high,grad,t = bounds
    o1 = 244948975*t < low*q
    o2 = 2*grad*t*q+high*t*t < 2*low*low*q
    u1 = 244948975*(q+t) < low*q or high*q+244948975*t < 244948974*q
    error = 2*grad*t*q+(6*q+high)*t*t
    u2 = error < (6*q*q-high*high)*q or error < (low*low-6*q*q)*q
    return o1,o2,u1,u2


def label_coordinates(seed):
    radii = [math.ceil(SCALE*Fraction(n,d)) for _,n,d,_ in seed['labels']]
    digits = [[u//192**j % 192 for j in range(5)] for u,*_ in seed['labels']]
    return radii,digits


def build_graph(seed, phases):
    radii,digits = label_coordinates(seed)
    size = len(digits)
    orth, cross = [0]*size, [0]*size
    for a in range(size):
        for b in range(a):
            o1,o2,u1,u2 = rejected(pair_witness(a,b,radii,digits,phases))
            if not (o1 or o2):
                orth[a] |= 1 << b
                orth[b] |= 1 << a
            if not (u1 or u2):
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


def joined(windows, pred):
    if len(windows) == 1:
        return windows[0]
    split = len(windows)//2
    start, n, h1 = joined(windows[:split], pred)
    _, m, h2 = joined(windows[split:], pred)
    return start, n+m, f'(checked_append {start} {pred} {n} {m} {h1} {h2})'


def write_checks(count, output):
    """Each module gets its own kernel process; the parent composes checked intervals."""
    root = 'QatlibOpenQuestions.OpenQuestions.MUB6'
    namespace = 'QatlibOpenQuestions.MUB6.Seed0Support'
    parts_folder = output.parent/'Seed0SupportChecks'
    parts_folder.mkdir(parents=True, exist_ok=True)
    prefix = ['@[expose] public section', f'namespace {namespace}',
              'open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover',
              'set_option maxRecDepth 10000', 'set_option maxHeartbeats 1000000', '']
    modules = []
    results = []
    for pred, total, name, size in [('checkMask',count,'Masks',240),('checkSym',741,'Symmetry',144)]:
        windows = []
        for start in range(0,total,size):
            stop = min(start+size,total)
            part = f'{name}{start}'
            modules.append(part)
            # Keep the original named intervals while composing smaller bounded-memory proofs.
            chunk_size, folder, stem = (64, "Seed0IndependentMasks", "Masks") if pred == "checkMask" else (32, "Seed0SymmetryRows", "Cross")
            sub = []
            imports = []
            for lo in range(start//chunk_size*chunk_size,stop,chunk_size):
                hi = min(lo+chunk_size,total)
                left,right = max(start,lo),min(stop,hi)
                mod = f"{stem}{lo}To{hi}"
                imports.append(f"public import {root}.{folder}.{mod}")
                proof = mod+".verified"
                if (left,right) != (lo,hi):
                    proof = f"(checked_subrange {pred} {proof} {left} {right-left} (by decide) (by decide))"
                sub.append((left,right-left,proof))
            _, length, term = joined(sub,pred)
            body = ["module","",f"public import {root}.Seed0CheckedSubrange",*imports,"",
                    "/-! Numeric interval of the actual seed-0 support graph.", "oq_supports: mub6","-/",
                    *prefix,"namespace "+part,"",
                    f"theorem verified : checkRange {start} {pred} {length} = true :=", "  "+term,
                    "#print axioms verified",f"end {part}",f"end {namespace}",""]
            (parts_folder/(part+".lean")).write_text("\n".join(body))
            windows.append((start,length,part+'.verified'))
        _, _, term = joined(windows, pred)
        results += [f'theorem {name.lower()}_checked : checkRange 0 {pred} {total} = true :=', '  '+term,'']
    out = ['module','',f'public import {root}.Seed0ColoringShape',*[f'public import {root}.Seed0SupportChecks.{m}' for m in modules],
           '', '/-! Combined finite checks of all four source support domains.', 'oq_supports: mub6','-/',
           *prefix, 'theorem covers_checked : checkRange 0 checkCover 741 = true := PhysicalColoring.covers',
           'theorem actual_domains : ∀ k : Fin 4, ∀ v : Fin 741, (domain k).testBit v.val = decide (k ≤ rank v) :=',
           '  PhysicalColoring.domains', '', *results, f'end {namespace}', '']
    output.write_text('\n'.join(out))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('--checks', type=Path)
    args = p.parse_args()
    source, phases = inputs()
    orth, cross = build_graph(source, phases)
    rounds, ranks, masks, choices = peel(orth, cross)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(data(orth, cross, rounds, ranks, masks, choices))
    if args.checks:
        write_checks(len(masks), args.checks)
    print('vertices',len(orth),'O',sum(x.bit_count() for x in orth)//2,'U',sum(x.bit_count() for x in cross)//2,
          'domain_sizes',[x.bit_count() for x in rounds],'masks',len(masks),flush=True)
