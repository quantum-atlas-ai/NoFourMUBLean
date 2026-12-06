"""Generate exact Stage C phase-window witnesses for any pinned released seed.

This is a witness generator, not a Lean proof. A failed original label or
traversal check is an error; it does not silently weaken a radius or scope.
"""

import argparse
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from types import ModuleType

import numpy as np

from check_atlas_tangent_norms import (
    EXPECTED_SHA256,
    UPSTREAM,
    gram_gap_positive,
    read_atlas,
    scaled_integers,
)
from check_seed0_hinted_cover import split_table_proof, unpack


NOTES = Path(__file__).resolve().parents[1] / "notes"
NORMS_SHA256 = "dcd9eb789eacbda82b61395bc54d13b49ec55b38779e8354ad27740a632e50df"


def pinned(path, sha256):
    value = path.read_bytes()
    if hashlib.sha256(value).hexdigest() != sha256:
        raise ValueError(f"unexpected contents of {path}")
    return value


def dyadic(hex_value):
    return Fraction.from_float(float.fromhex(hex_value))


def source_parameters(source, output, bits, index, trace_path, trace_sha256):
    if not 0 <= index < 2775:
        raise ValueError("seed outside the released atlas")
    if bits < 64:
        raise ValueError("tangent precision must be at least 64 bits")
    namespace = f"NoFourMUBs.KernelAtlas.Seed{index}Check"
    title = f"published seed {index} at its exact radian centre and dyadic frame"
    head = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
    if head != UPSTREAM:
        raise ValueError("unexpected NoFourMUBs revision")
    subprocess.run(["git", "-C", source, "diff", "--quiet", "HEAD", "--",
                    "kernel_atlas/generators", "proof/atlas", "proof/seed_atlas/cert"], check=True)
    trace = json.loads(gzip.decompress(pinned(trace_path, trace_sha256)))
    norms = json.loads(gzip.decompress(pinned(NOTES / "atlas-tangent-norm-bounds.json.gz", NORMS_SHA256)))
    if any(record["upstream"] != UPSTREAM or record["atlas_sha256"] != EXPECTED_SHA256
           for record in (trace, norms)):
        raise ValueError("unexpected Stage C source revision")
    if trace["index"] != index or trace["den"] != 192 or not trace["result"]["ok"]:
        raise ValueError("unexpected Stage C trace")
    seeds = read_atlas()
    if len(seeds) != 2775 or len(norms["bounds"]) != len(seeds):
        raise ValueError("seed or tangent-norm inventory mismatch")
    seed = seeds[index]
    column, full = norms["bounds"][index]
    _, rows, tcol, tnorm = scaled_integers(seed, (column, full))
    if not (gram_gap_positive(rows, tnorm) and all(gram_gap_positive(rows[i::6], tcol) for i in range(6))):
        raise ValueError("the published tangent norm bounds fail")
    center = list(map(dyadic, seed["P"]))
    tangent = list(map(dyadic, seed["U"]))
    if len(center) != 36 or len(tangent) != 144:
        raise ValueError("unexpected dimensions of the published seed")
    denominator = max(x.denominator for x in tangent)
    if denominator <= 0 or denominator & (denominator - 1) or any(
        (denominator*x).denominator != 1 for x in tangent
    ):
        raise ValueError("the published tangent frame is not represented exactly")
    frame = [[[int(denominator * tangent[4 * (6*j + i) + k]) for i in range(6)]
              for j in range(6)] for k in range(4)]
    center = [center[i:i+6] for i in range(0, 36, 6)]
    r, n, column, full = map(dyadic, (seed["r"], seed["n"], column, full))
    radii = {"rH": r, "n": n, "rcol": column*r+n, "rF": full*r+n}
    sys.path.insert(0, str(source / "kernel_atlas/generators"))
    import seed_stagec as checker

    checker.DT = denominator
    checker.KT2.G2BITS = 64
    inputs = {"Prad": center, "That": frame, "rads": radii}
    low = checker.checker_data(inputs)
    checker.KT2.G2BITS = bits
    data = checker.checker_data(inputs)
    if any(data[k] != low[k] for k in ("R5", "W0", "EP", "EU", "epsU", "epsP")) or any(
        vars(data[k]) != vars(low[k]) for k in ("par", "tc", "tp")
    ):
        raise ValueError("the new tangent scale changed physical inputs")
    if len(trace["labels"]) != trace["result"]["labels"]:
        raise ValueError("trace label count mismatch")
    if not trace["labels"] or len(trace["terminal_bins"]) != trace["result"]["bins"]:
        raise ValueError("trace has no labels or mismatches its terminal-bin count")
    if any(not 0 <= owner < len(trace["labels"]) for _, owner in trace["terminal_bins"]):
        raise ValueError("trace terminal-bin owner out of range")
    labels = []
    for addr, numerator, den, _ in trace["labels"]:
        if not 0 <= addr < 192**5:
            raise ValueError("packed label address outside the published grid")
        original = Fraction(numerator, den)
        radius = Fraction(checker.KB.ceil_fr(original * checker.KL.SDEN), checker.KL.SDEN)
        if not 0 < original <= radius < Fraction(1, 10):
            raise ValueError("label radius fails its checker bounds")
        labels.append((unpack(addr), radius, None))
    if len(labels) != len(trace["labels"]):
        raise ValueError("unexpected number of original label centers")
    output.mkdir(parents=True, exist_ok=True)
    checker.write_data(output, namespace, title, data, center)
    split_table_proof(output / "Data.lean")
    checker.write_t2data(output, namespace, title, data)
    tangent_source = output / "T2Data.lean"
    tangent_source.write_text(tangent_source.read_text().replace("DT = 2^60", f"DT = {denominator}"))
    checker.write_labels(output, namespace, title, labels, trace["result"]["bins"],
                         "original candidate centers and outward dyadic radii")
    return checker, data, labels


def scaled_traversal(checker, bits, labels):
    path = Path(checker.KL2.__file__)
    upstream = path.read_text()
    if upstream.count("<< 64") != 2:
        raise ValueError("the tangent mirror changed, so recheck its scale")
    mirror = ModuleType("scaled_tangent_mirror")
    mirror.__file__ = str(path)
    exec(compile(upstream.replace("<< 64", f"<< {bits}"), str(path), "exec"), vars(mirror))
    centers = np.array([w for w, _, _ in labels], dtype=np.int64)
    limit = np.array([
        int(6*192**2*(s-checker.KL.XBAR)**2) if s >= checker.KL.XBAR else -1
        for _, s, _ in labels
    ], dtype=np.int64)

    def first_label(ticks, lab):
        if lab is not labels:
            raise ValueError("the traversal changed the original labels")
        distance = (np.array(ticks, dtype=np.int64)-centers+96) % 192-96
        scores = 6*(distance**2).sum(1)-distance.sum(1)**2
        matches = np.flatnonzero(scores <= limit)
        return int(matches[0]) if len(matches) else None

    # All five distances are signed ticks in [-96, 95]. The quadratic score
    # and the integral threshold fit in int64, so this lookup remains exact.
    checker.KL.first_label = first_label
    return mirror.run


def replay_window(run, data, lab, a, b):
    roots = data["R5"]
    if len(roots) != 5 or any(len(x) != 12 for x in roots):
        raise ValueError("unexpected phase root inventory")
    args = [data[k] for k in ("par", "tc", "t2", "W0")]
    counts = Counter()
    proofs = []
    for k, third in enumerate(roots[2]):
        local_roots = [roots[0], roots[1], [third], roots[3], roots[4]]
        accepted, stats, hints = run(*args, local_roots, only=(a, b), labels=lab)
        if not accepted:
            raise ValueError(f"phase window {(a, b)}, third root {k}, requires further witnesses")
        counts.update({f"{name}_{depth}": count for (name, depth), count in stats.items()})
        proofs.append({"third_root_index": k, "third_root_tick": third[0],
                       "accepted_with_simple_labels": True, "hints": hints[a, b]})
    return dict(counts), proofs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("no_four_mubs", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--trace", type=Path, required=True)
    parser.add_argument("--trace-sha256", required=True)
    parser.add_argument("--bits", type=int, default=96)
    parser.add_argument("--window", nargs=2, type=int, metavar=("ROW", "COL"))
    args = parser.parse_args()
    if not 0 <= args.seed < 2775 or args.bits < 64 or (args.window and any(not 0 <= x < 12 for x in args.window)):
        parser.error("use a published seed index, at least 64 bits and phase indices from 0 to 11")
    checker, data, labels = source_parameters(
        args.no_four_mubs.resolve(), args.output, args.bits,
        args.seed, args.trace, args.trace_sha256)
    digest = hashlib.sha256((args.output / "T2Data.lean").read_bytes()).hexdigest()
    run = scaled_traversal(checker, args.bits, labels)
    windows = [args.window] if args.window else [(i, j) for i in range(12) for j in range(12)]
    for a, b in windows:
        counts, roots = replay_window(run, data, labels, a, b)
        record = {"seed": args.seed, "window": [a, b], "tangent_bits": args.bits,
                  "trace_sha256": args.trace_sha256, "atlas_sha256": EXPECTED_SHA256,
                  "label_count": len(labels),
                  "tangent_data_sha256": digest, "all_accepted_with_simple_labels": True,
                  "counts": counts, "third_roots": roots,
                  "refined_label_candidates": [], "uncovered_candidates": []}
        path = args.output / f"Slab{a:02}_{b:02}.json"
        path.write_text(json.dumps(record, indent=2) + "\n")
        print(f"{a},{b}: {sum(len(r['hints']) for r in roots)} ordered hints", flush=True)


if __name__ == "__main__":
    main()
