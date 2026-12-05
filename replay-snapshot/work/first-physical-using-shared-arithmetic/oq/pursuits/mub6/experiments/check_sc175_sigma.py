"""Recompute SC175's rational operator and diagonal-dominance inequalities from the pinned release."""

import argparse
import ast
from fractions import Fraction
from functools import cache
import hashlib
import json
from math import factorial
from pathlib import Path
import re

from project_sc175_arithmetic import RELEASE, source_text


def field(source: str, name: str) -> str:
    return re.search(rf"^  {name} := (.+)$", source, re.MULTILINE)[1]


def quotient(source: str) -> Fraction:
    values = [int(x) for x in re.findall(r"-?\d+", source)]
    if len(values) not in (1, 2):
        raise ValueError(f"unexpected rational literal {source}")
    return Fraction(*values)


def phase_table(source: str) -> list[list[Fraction]]:
    text = re.sub(r"\(\((-?\d+) : ℚ\) / (\d+)\)", r"'\1/\2'", field(source, "PqL"))
    text = re.sub(r"\((-?\d+) : ℚ\)", r"'\1'", text)
    return [[Fraction(x) for x in r] for r in ast.literal_eval(text)]


def rounded_phase(x: Fraction, order: int, scale: int) -> tuple[int, int]:
    term_re, term_im = Fraction(1), Fraction(0)
    re_sum, im_sum = Fraction(0), Fraction(0)
    for j in range(1, order + 1):
        re_sum += term_re
        im_sum += term_im
        term_re, term_im = -term_im * x / j, term_re * x / j

    def nearest(y: Fraction) -> int:
        z = y * scale + Fraction(1, 2)
        return z.numerator // z.denominator

    return nearest(re_sum), nearest(im_sum)


def check(upstream: Path) -> dict:
    files = {name: source_text(upstream, "X/SC175/" + name) for name in ("Sigma", "Data", "T2Data")}
    sigma, tangent = files["Sigma"], files["T2Data"]
    ep = ast.literal_eval(field(sigma, "EPL"))
    angles = phase_table(files["Data"])
    bits, order = int(field(sigma, "p")), int(field(sigma, "nT"))
    scale, eps = 2**bits, quotient(field(sigma, "epsP"))
    indices = range(6)
    for a in indices:
        for b in indices:
            x = -angles[a][b]
            if (rounded_phase(x, order, scale) != ep[a][b] or abs(x) / (order + 1) > Fraction(1, 2)
                    or 2 * abs(x)**order / factorial(order) + Fraction(1, scale) > eps):
                raise ValueError(f"original Taylor grid failed at {(a, b)}")

    @cache
    def weight(a: int, b: int, c: int) -> tuple[int, int]:
        u, v = ep[a][c]
        x, y = ep[b][c]
        return u*x + v*y, u*y - v*x

    @cache
    def cq(a: int, b: int, c: int, d: int) -> Fraction:
        u, v = weight(a, b, c)
        x, y = weight(a, b, d)
        return Fraction(u*x + v*y, scale**4)

    omega = eps*(1 + eps) + eps
    gamma = omega*(1 + omega) + omega
    residual = quotient(re.search(r"def e0q : ℚ := (.+)", sigma)[1])
    singular = quotient(re.search(r"def sigmaq : ℚ := (.+)", sigma)[1])
    norm_square = Fraction(0)
    for a in indices:
        for b in indices:
            weights = [weight(a, b, c) for c in indices]
            re_sum = sum(u for u, _ in weights) - (6*scale**2 if a == b else 0)
            norm_square += Fraction(re_sum**2 + sum(v for _, v in weights)**2, scale**4)
    operator_slack = residual**2 - norm_square - 1296*omega**2
    lower = ast.literal_eval(field(sigma, "Lrows"))
    shift, penalty = quotient(field(sigma, "s")), int(field(sigma, "cpen"))
    lden = 2**int(field(sigma, "Lden"))
    frame = ast.literal_eval(field(tangent, "TpL"))
    offset, frame_den = int(field(tangent, "OT")), int(field(tangent, "DT"))
    if len(frame) != 144 or [len(row) for row in lower] != list(range(1, 37)):
        raise ValueError("unexpected original frame or triangular matrix shape")
    if operator_slack < 0 or residual < 0 or singular < 0 or penalty < 0 or singular**2 + 36*gamma > shift:
        raise ValueError("invalid operator or singular-value scalar inequality")

    def remainder(i: int, j: int) -> Fraction:
        p, q = divmod(i, 6)
        u, v = divmod(j, 6)
        diag = sum(cq(p, b, q, v) + cq(b, p, q, v) for b in indices) if p == u else 0
        mt = (diag - cq(p, u, q, v) - cq(u, p, q, v)) / 2
        frame_product = sum((frame[36*k+i] - offset)*(frame[36*k+j] - offset) for k in range(4))
        rank_term = int(p == u) + int(q == v) + Fraction(frame_product, frame_den**2)
        lower_product = Fraction(sum(x*y for x, y in zip(lower[i], lower[j])), lden**2)
        return mt + penalty*rank_term - (shift if i == j else 0) - lower_product

    r = [[remainder(i, j) for j in range(36)] for i in range(36)]
    margins = []
    for i in range(36):
        row = r[i][i] - sum(abs(r[i][j]) for j in range(36) if i != j)
        col = r[i][i] - sum(abs(r[j][i]) for j in range(36) if i != j)
        if min(row, col) < 0:
            raise ValueError(f"diagonal dominance failed at {divmod(i, 6)}")
        margins.append([str(row), str(col)])
    return {
        "upstream": RELEASE, "method": "independent exact rational computation",
        "source_sha256": {n: hashlib.sha256(s.encode()).hexdigest() for n, s in files.items()},
        "taylor_grid_entries": 36, "remainder_entries": 1296, "operator_square_slack": str(operator_slack),
        "row_column_margins": margins,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.upstream), indent=2))
