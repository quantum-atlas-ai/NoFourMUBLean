"""Certify which source phase enclosures fit inside a permuted 7/40 Fourier neighborhood."""

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path

from check_atlas_tangent_norms import (
    EXPECTED_SHA256,
    UPSTREAM,
    gram_gap_positive,
    read_atlas,
    scaled_integers,
)
from check_seed_atlas_cap_rows import decode_dyadic

PI_LO = Fraction(314159265358979323846, 10**20)
PI_HI = PI_LO + Fraction(1, 10**20)
RHO = Fraction(7, 40)
RANGE = range(6)


def horizontal_square(x):
    """Frobenius square after removing row and column means in the 36 real phases."""
    rs = [sum(x[6 * i : 6 * i + 6]) for i in RANGE]
    cs = [sum(x[j::6]) for j in RANGE]
    total = sum(rs)
    return (
        sum(
            (36 * x[6 * i + j] - 6 * rs[i] - 6 * cs[j] + total) ** 2
            for i in RANGE
            for j in RANGE
        )
        / 36**2
    )


def witness(seed, pair, index):
    center = [decode_dyadic(x) for x in seed["P"]]
    r, n, lam = map(decode_dyadic, (seed["r"], seed["n"], pair[1]))
    budget = RHO - lam * r - n
    if min(r, n, lam, budget) <= 0:
        return None
    mid = (PI_HI + PI_LO) / 2
    k = [
        round(3 * (center[6 * i + j] - center[6 * i] - center[j] + center[0]) / mid)
        for i in RANGE
        for j in RANGE
    ]
    residue = [v % 6 for v in k]
    for i in RANGE:
        cols = residue[6 * i : 6 * i + 6]
        if sorted(cols) != list(RANGE):
            continue
        rows = residue[cols.index(1) :: 6]
        if sorted(rows) == list(RANGE) and all(
            (rows[h] * cols[j]) % 6 == residue[6 * h + j] for h in RANGE for j in RANGE
        ):
            break
    else:
        return None

    # The squared norm of hor(P - pi*k/3) is convex in pi. Both rational endpoints suffice.
    squares = [
        horizontal_square([x - pi * v / 3 for x, v in zip(center, k)])
        for pi in (PI_LO, PI_HI)
    ]
    if max(squares) > budget**2:
        return None
    _, matrix, _, lam_num = scaled_integers(seed, pair)
    if not gram_gap_positive(matrix, lam_num):
        raise ValueError(f"unproved tangential operator bound for seed {index}")
    winding = [
        (k[6 * i + j] - (rows[i] * cols[j]) % 6) // 6 for i in RANGE for j in RANGE
    ]
    if any(
        k[6 * i + j] != (rows[i] * cols[j]) % 6 + 6 * winding[6 * i + j]
        for i in RANGE
        for j in RANGE
    ):
        raise ValueError("invalid sixth-root lifting")
    return {
        "index": index,
        "rows": rows,
        "columns": cols,
        "winding": winding,
        "budget": str(budget),
        "center_square_lo": str(squares[0]),
        "center_square_hi": str(squares[1]),
    }


def check(bounds):
    data = json.loads(gzip.decompress(bounds.read_bytes()))
    seeds = read_atlas()
    if (
        data["atlas_sha256"] != EXPECTED_SHA256
        or data["upstream"] != UPSTREAM
        or len(data["bounds"]) != len(seeds)
        or len(seeds) != 2775
    ):
        raise ValueError("wrong source or bounds")
    return [
        record
        for i, (seed, pair) in enumerate(zip(seeds, data["bounds"]))
        if (record := witness(seed, pair, i)) is not None
    ]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("bounds", type=Path)
    p.add_argument("--witnesses", type=Path)
    args = p.parse_args()
    records = check(args.bounds)
    raw = (json.dumps(records, separators=(",", ":"), sort_keys=True) + "\n").encode()
    if args.witnesses is not None:
        with (
            args.witnesses.open("wb") as f,
            gzip.GzipFile(filename="", fileobj=f, mode="wb", mtime=0) as g,
        ):
            g.write(raw)
    print(
        json.dumps(
            {
                "total_source_seeds": 2775,
                "certified_enclosures": len(records),
                "witnesses_sha256": hashlib.sha256(raw).hexdigest(),
                "first_seed": records[0]["index"] if records else None,
                "last_seed": records[-1]["index"] if records else None,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
