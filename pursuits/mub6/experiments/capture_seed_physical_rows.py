"""Capture exact upper-triangular Stage C pair witnesses for a pinned seed.

The original label order and outward radii are unchanged. A pair is removed
only by the original exact direct inequality or an exact checked joint hint.
This JSON is witness data, not a Lean theorem or a no-clique certificate.
"""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path

import numpy as np

from check_atlas_tangent_norms import EXPECTED_SHA256, UPSTREAM, read_atlas
from replay_seed_stagec_precision import source_parameters


def direct_exclusions(a, b, ra, rb, par, EU, KB):
    zr = EU[0][0] + sum(EU[(x-y) % 192][0] for x, y in zip(a, b))
    zi = EU[0][1] + sum(EU[(x-y) % 192][1] for x, y in zip(a, b))
    norm = zr*zr + zi*zi
    correction = 2 * par.pihi * KB.S6HI * (ra+rb) + 6 * par.epsU
    scale = Fraction(2**par.p)
    return ((correction*scale)**2 < norm,
            ((KB.S6HI+correction)*scale)**2 < norm
            or (0 < KB.S6LO-correction and norm < ((KB.S6LO-correction)*scale)**2))


def capture(checker, data, labels, seed, start, stop):
    KB, KJ, SC = checker.KB, checker.KJ, checker.SC
    par, tc, tp, t2, W0, EU, EP = (
        data[k] for k in ("par", "tc", "tp", "t2", "W0", "EU", "EP"))
    centers = np.array([w for w, _, _ in labels]) / 192.0
    radii = np.array([float(r) for _, r, _ in labels])
    sr = [Fraction(r.numerator * (2**30 // r.denominator), 2**30) for _, r, _ in labels]
    if any(r != x[1] for r, x in zip(sr, labels)):
        raise ValueError("the original pair checker would truncate a label radius")
    constants = KJ.consts(par, par.epsU, tp, tc)
    label_data = [KJ.label_data(par, tc, W0, EU, EP, w) for w, _, _ in labels]
    P = np.array([float.fromhex(x) for x in seed["P"]]).reshape(6, 6) / SC.TWO_PI
    frame = np.array([float.fromhex(x) for x in seed["U"]]).reshape(36, 4)
    propose = KJ.LSMult(centers, radii, SC.cis_centre(P), frame, tp.rHbar)
    for i in range(start, stop):
        retained = {"O": 0, "U": 0}
        hints = {"O": {}, "U": {}}
        stats = Counter()
        for j in range(i, len(labels)):
            a, b = labels[i][0], labels[j][0]
            for typ, excluded in zip(("O", "U"), direct_exclusions(a, b, sr[i], sr[j], par, EU, KB)):
                if excluded:
                    stats["direct"+typ] += 1
                    continue
                if i != j:
                    y0, y1, ye = propose(i, j, typ)
                    first = KJ.per_label(par, t2, label_data[i], y0)
                    second = KJ.per_label(par, t2, label_data[j], y1)
                    if KJ.joint_check(constants, typ, first, second, sr[i], sr[j],
                                      KJ.pair_q(EU, a, b), ye):
                        hints[typ][j] = int(checker.enc(y0, y1, ye))
                        stats["joint"+typ] += 1
                        continue
                retained[typ] |= 1 << j
                stats["kept"+typ] += 1
        for typ in ("O", "U"):
            if sum(stats[k+typ] for k in ("direct", "joint", "kept")) != len(labels)-i:
                raise ValueError("incomplete row")
        yield {"index": i, "retained": retained, "joint_hints": hints, "stats": dict(stats)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("no_four_mubs", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--trace", type=Path, required=True)
    parser.add_argument("--trace-sha256", required=True)
    parser.add_argument("--bits", type=int, default=96)
    parser.add_argument("--start", type=int, required=True)
    parser.add_argument("--stop", type=int, required=True)
    args = parser.parse_args()
    checker, data, labels = source_parameters(
        args.no_four_mubs.resolve(), args.output, args.bits,
        args.seed, args.trace, args.trace_sha256)
    if not 0 <= args.start < args.stop <= len(labels):
        parser.error("row interval is outside the original label inventory")
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    for row in capture(checker, data, labels, read_atlas()[args.seed], args.start, args.stop):
        record = {"upstream": UPSTREAM, "atlas_sha256": EXPECTED_SHA256,
                  "seed": args.seed, "trace_sha256": args.trace_sha256,
                  "bits": args.bits, "label_count": len(labels),
                  "source_sha256": {f: digest(args.output/f) for f in ("Data.lean", "T2Data.lean", "L2Data.lean")},
                  "row": row}
        path = args.output / f"PhysicalRow{row['index']:04}.json"
        if path.exists():
            if json.loads(path.read_text()) != json.loads(json.dumps(record)):
                raise ValueError(f"existing row differs: {path}")
        else:
            with path.open("x") as out:
                json.dump(record, out, indent=2)
                out.write("\n")
        print(path, row["stats"], flush=True)


if __name__ == "__main__":
    main()
