"""Rebind the published Hessian and reproduce the integer Gram witness in the Lean file."""

import argparse
import gzip
import hashlib
import json
import math
from pathlib import Path

SHA = "eab010d5a006c0df3d51d0846e08d0e5df8db4c95644828e5eef16f8d57c5e1a"
SCALE = 2**32
CENTER = 5377 * 2**20
BEGIN = "-- BEGIN generated integer matrices\n"
END = "-- END generated integer matrices\n"


def matrices(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA:
        raise ValueError("unexpected seed-0 proposal gzip")
    source = json.loads(gzip.decompress(raw))
    z = source["normal_hessian"]
    if source["denominator"] != SCALE or len(z) != 21 or any(len(r) != 16 for r in z):
        raise ValueError("unexpected Hessian dimensions or denominator")
    gram = [[sum(r[i] * r[j] for r in z) for j in range(16)] for i in range(16)]
    # Round each triangular step on the integer lattice. The independent Gram check
    # below proves the bound, regardless of how this candidate was obtained.
    l = [[0] * 16 for _ in range(16)]
    for i in range(16):
        for j in range(i + 1):
            target = (CENTER**2 if i == j else 0) - gram[i][j]
            rem = target - sum(l[i][k] * l[j][k] for k in range(j))
            if i == j:
                q = math.isqrt(rem)
                l[i][j] = q + (4 * rem >= (2 * q + 1)**2)
            else:
                q, r = divmod(rem, l[j][j])
                l[i][j] = q + (2 * r >= l[j][j])
    factor = [list(row) for row in zip(*l, strict=True)]
    defects = [
        gram[i][j] + sum(r[i] * r[j] for r in factor) - (CENTER**2 if i == j else 0)
        for i in range(16) for j in range(16)
    ]
    worst = max(map(abs, defects))
    if worst > 2**37:
        raise ValueError("integer Gram certificate fails")
    return z, factor, worst


def declaration(name, rows):
    body = ",\n".join("  ![" + ", ".join(map(str, row)) + "]" for row in rows)
    return f"def {name} : Matrix (Fin {len(rows)}) (Fin 16) ℤ := ![\n{body}]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proposal", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    z, factor, worst = matrices(args.proposal)
    text = args.lean.read_text()
    prefix, remainder = text.split(BEGIN)
    current, suffix = remainder.split(END)
    expected = declaration("numerator", z) + "\n" + declaration("slackNumerator", factor)
    if args.write:
        args.lean.write_text(prefix + BEGIN + expected + END + suffix)
    elif expected != current:
        raise ValueError("Lean source matrices differ from the rebound data")
    print(json.dumps({"rows": 21, "cols": 16, "tested_gram_entries": 256,
                      "largest_absolute_integer_defect": worst, "allowed": 2**37}))


if __name__ == "__main__":
    main()
