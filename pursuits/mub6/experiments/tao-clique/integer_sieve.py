"""Independently replay all five Tao sieve levels using outward integer bounds."""

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

SCALE = 10**8
PHASE_ERROR = 2
PI_FLOOR = Fraction(314159265358979323846, 10**20)
PI_UPPER = PI_FLOOR + Fraction(1, 10**20)
EXPONENTS = np.array(((0,0,1,1,2,2), (0,1,0,2,2,1), (0,1,2,0,1,2),
                      (0,2,2,1,0,1), (0,2,1,2,1,0)), dtype=np.int64)


def phase_table():
    table, high = [], []
    for k in range(576):
        q = 2 * PI_FLOOR * k / 576
        coords = [Fraction(), Fraction()]
        term = Fraction(1)
        for i in range(64):
            coords[i % 2] += term if i % 4 < 2 else -term
            term *= q / (i + 1)
        rounded = [round(coord * SCALE) for coord in coords]
        assert all(abs(coord - Fraction(num, SCALE)) <= Fraction(1, 2*SCALE)
                   for coord, num in zip(coords, rounded))
        table.append(rounded)
        high.append([round(coord * 10**16) for coord in coords])
    if any(abs(num) > SCALE for pt in table for num in pt):
        raise ValueError("unexpected integer table amplitude")
    return table, high


def blocks(previous, m):
    if previous is None:
        yield np.array(list(itertools.product(range(m), repeat=5)), dtype=np.int64)
    else:
        choices = np.array(list(itertools.product(range(2), repeat=5)), dtype=np.int64)
        for i in range(0, len(previous), 500):
            yield (2*previous[i:i+500,None,:] + choices[None,:,:]).reshape(-1,5)


def sift(group, m, ax, ay, witness, on_rejections=None):
    q, e = SCALE, PHASE_ERROR
    t = math.ceil(q * PI_UPPER / m)
    t2 = (t*t + q - 1) // q
    sqrt6_lo = math.isqrt(6*q*q)
    n1 = n2 = 0
    for col in range(6):
        if not len(group):
            break
        k = ((3*(2*group + 1) - 2*m*EXPONENTS[:,col]) % (6*m)) * (576 // (6*m))
        x, y = ax[k], ay[k]
        sx, sy = q + x.sum(1), y.sum(1)
        score = sx*sx + sy*sy
        low, high = sqrt6_lo - 5*t - 5*e, sqrt6_lo + 1 + 5*t + 5*e
        first = score > high**2
        if low > 0:
            first |= score < low**2
        # Floating sqrt only proposes an integer; the following exact inequality validates it.
        norm_up = np.sqrt(score).astype(np.int64) + 1
        if not ((norm_up >= 0) & (norm_up <= 8*q) & (norm_up*norm_up >= score)).all():
            raise ArithmeticError("invalid upper bound on the midpoint norm")
        gradient = np.abs(sx[:,None]*y - sy[:,None]*x).sum(1)
        gradient_up = (gradient + q - 1)//q + 60*e
        score_error = 5*e*(12*q + 5*e)
        second = np.abs(score - 6*q*q) > (
            score_error + 2*t*gradient_up + t2*(25*q + 5*(norm_up + 5*e)))
        if not witness:
            rows = np.flatnonzero(~first & second)
            if len(rows):
                i = int(rows[0])
                witness.update(column=col, digits=group[i].tolist(), table_indices=k[i].tolist(),
                               radius_upper=int(norm_up[i]), halfwidth_upper=t)
        n1 += int(first.sum())
        n2 += int((~first & second).sum())
        rejected = first | second
        if on_rejections is not None and rejected.any():
            on_rejections(m, col, group[rejected])
        group = group[~rejected]
    return group, n1, n2


def replay(table, terminal_output=None, on_rejections=None):
    # On m >= 6, t < q, |sx| <= 6q, |sy| <= 5q and gradient <= 55q^2.
    # Every integer product or sum, including the quadratic RHS, is below 180q^2.
    if 180*SCALE**2 >= np.iinfo(np.int64).max:
        raise OverflowError("integer accumulator capacity")
    ax, ay = np.array(table, dtype=np.int64).T
    published = json.loads(Path(__file__).with_name("graph.json").read_text())["levels"]
    previous = None
    results = []
    for level in published:
        m = level["M"]
        if m not in (6,12,24,48,96):
            raise ValueError("unexpected level")
        pieces = []
        witness = {}
        tested = first = second = 0
        for group in blocks(previous, m):
            tested += len(group)
            survivors, n1, n2 = sift(group, m, ax, ay, witness, on_rejections)
            pieces.append(survivors)
            first += n1
            second += n2
        previous = np.concatenate(pieces)
        digest = hashlib.sha256(json.dumps(previous.tolist(), separators=(",", ":")).encode()).hexdigest()
        record = {"M":m, "tested":tested, "kept":len(previous), "sha256":digest}
        if record != level or tested != len(previous) + first + second:
            raise ValueError(f"replay disagrees with upstream at subdivision {m}")
        results.append({**record, "linear_rejections":first, "quadratic_rejections":second,
                        "quadratic_witness":witness or None})
    if terminal_output is not None:
        terminal_output.write_text(json.dumps(previous.tolist(), separators=(",", ":")))
    return results


def lean_table(table, high):
    def array(name, rows):
        chunks = []
        defs = []
        for j in range(0,len(rows),32):
            chunk = rows[j:j+32]
            lines = [", ".join(f"({x}, {y})" for x,y in chunk[i:i+4]) for i in range(0,len(chunk),4)]
            part = f"{name}Part{j//32}"
            chunks.append(part)
            defs.append(f"def {part} : Array (Int × Int) := #[\n  " + ",\n  ".join(lines) + "]")
        cases = [f"    | {i} => {chunk}" for i,chunk in enumerate(chunks)]
        defs.append(f"def {name} (k : Nat) : Int × Int :=\n  let rows := match k / 32 with\n"
                    + "\n".join(cases) + "\n    | _ => #[]\n  rows[k % 32]?.getD (0,0)")
        return "\n\n".join(defs) + "\n"
    return ("module\n\n/-! Rounded coordinates of the order-576 Tao phase table.\n"
            "oq_supports: mub6\n-/\n\n@[expose] public section\n"
            "namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid\n\n"
            + array("integerTable", table) + "\n" + array("highTable", high)
            + "\nend QatlibOpenQuestions.MUB6.TaoPhaseGrid\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean-table", type=Path)
    p.add_argument("--terminal-bins", type=Path, help="save the digest-checked final bins in source order")
    args = p.parse_args()
    table, high = phase_table()
    if args.lean_table:
        args.lean_table.write_text(lean_table(table, high))
    print(json.dumps(replay(table, args.terminal_bins), indent=2))
