"""Check the integer column sieve on all coarse cells and optionally replay the four published frontiers."""
import argparse
from fractions import Fraction
from itertools import product
import json
import math
from pathlib import Path
import subprocess
import sys

from check_atlas_tangent_norms import CERT_DIR, UPSTREAM, read_atlas
from check_seed0_first_order_pair import inputs
from check_seed_atlas_cap_rows import decode_dyadic
from export_first_hc1_input_check import released_centers

SCALE = 10**8


def band(level, radius):
    tolerance = Fraction(44, 7) * (Fraction(5, 2*level) + Fraction(49, 20)*radius) + Fraction(33, 1000)
    return math.floor(SCALE * (Fraction(2449, 1000)-tolerance)), math.ceil(SCALE * (Fraction(49, 20)+tolerance))


def center_ticks(record):
    return [math.floor(576*p + Fraction(1, 2)) for p in released_centers(record["P"])]


def coarse(table, center, radius):
    """Share a three-digit prefix and a two-digit suffix between all physical column tests."""
    low, high = band(12, radius)
    low2, high2 = low*low, high*high

    def partials(column, rows):
        choices = []
        for row in rows:
            ticks = [0] if row == 0 else [24*(2*d+1) for d in range(12)]
            choices.append([table[(k-center[6*row+column]) % 576] for k in ticks])
        return [(sum(z[0] for z in parts), sum(z[1] for z in parts)) for parts in product(*choices)]

    left = [partials(i, (0, 1, 2, 3)) for i in range(6)]
    right = [partials(i, (4, 5)) for i in range(6)]
    by_column = [0]*6
    by_digit = [0]*12
    for abc in range(12**3):
        for de in range(12**2):
            for col in range(6):
                x, y = left[col][abc]
                u, v = right[col][de]
                energy = (x+u)**2 + (y+v)**2
                if energy < low2 or energy > high2:
                    by_column[col] += 1
                    by_digit[abc//144] += 1
                    break
    return {"low": low, "high": high, "rejected": sum(by_column), "remaining": 12**5-sum(by_column),
            "first_rejecting_column": by_column, "rejected_by_first_digit": by_digit}


def compare(upstream, record, geometry, table, center, radius):
    """Compare exact flags with original floating masks; require the published terminal trace digest."""
    if subprocess.check_output(["git", "-C", str(upstream), "rev-parse", "HEAD"], text=True).strip() != UPSTREAM:
        raise ValueError("wrong NoFourMUBs release")
    subprocess.run(["git", "-C", str(upstream), "diff", "--exit-code", "HEAD", "--",
                    str(CERT_DIR), "proof/atlas/stagec.py"], check=True)
    sys.path.insert(0, str(upstream/CERT_DIR))
    import numpy as np
    import seedcert
    import stagec

    args = seedcert.stage_c_args(seedcert.Ball(record))
    pc, tang = args["P"], args["T"]
    k, phases = stagec.opnorm_bound(pc), stagec.cis_centre(pc)
    rc, rf = args["rcol"], args["rF"]
    if Fraction.from_float(rc) != radius:
        raise ValueError("the source and the integer filter have different column radii")
    # A coordinate sum is below 6.1e8; both squared coordinates fit jointly in signed int64.
    ints = np.array(table, dtype=np.int64)
    if np.abs(ints).max() > SCALE:
        raise ValueError("integer phase table exceeds the accumulation bound")
    offsets = np.array(center, dtype=np.int64).reshape(6, 6)
    kept = None
    trace, rows = {}, []
    for level in (12, 24, 48, 96):
        if kept is None:
            digit = (np.arange(level) + 0.5) / level
            states = np.stack(np.meshgrid(*([digit]*5), indexing="ij"), axis=-1).reshape(-1, 5)
        else:
            digit = (np.arange(2)+0.5)/level - 0.5/(level//2)
            shifts = np.stack(np.meshgrid(*([digit]*5), indexing="ij"), axis=-1).reshape(-1, 5)
            states = (kept[:, None, :] + shifts[None, :, :]).reshape(-1, 5)
        low, high = band(level, radius)
        parts = []
        rejected = single_kept = overlap = 0
        for start in range(0, len(states), 4096):
            chunk = states[start:start+4096]
            ticks = np.column_stack((np.zeros(len(chunk), dtype=np.int64), 3*stagec._toint(chunk)))
            sums = ints[(ticks[:, :, None]-offsets[None, :, :]) % 576].sum(axis=1)
            energy = (sums*sums).sum(axis=2)
            flag = ((energy < low*low) | (energy > high*high)).any(axis=1)
            single = stagec.single_tests(chunk, pc, rc, level, k, phases, rf)
            eligible = chunk[single]
            keep = stagec.tangent_tests(eligible, pc, rc, level, k, phases, rf, tang, args["rH"], args["nN"])
            parts.append(eligible[keep])
            rejected += int(flag.sum())
            single_kept += int(single.sum())
            overlap += int((flag & single).sum())
        kept = np.concatenate(parts)
        stagec._trace_bins(trace, kept)
        rows.append({"level": level, "visited": len(states), "integer_rejections": rejected,
                     "integer_survivors": len(states)-rejected, "source_single_survivors": single_kept,
                     "source_survivors": len(kept), "flags_among_source_single_survivors": overlap})
    if trace["bins"] != geometry["trace"]["bins"] or trace["bins_sha"] != geometry["trace"]["bins_sha"]:
        raise ValueError("replayed subdivision does not reproduce the pinned trace")
    return {"levels": rows, "source_bins_sha": trace["bins_sha"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="original pinned release with NumPy and python-flint available")
    args = parser.parse_args()
    geom, phase_table = inputs()
    first = read_atlas()[0]
    rounded = center_ticks(first)
    col_radius = decode_dyadic(geom["args_hex"]["rcol"])
    result = {"coarse": coarse(phase_table, rounded, col_radius)}
    if args.upstream:
        result.update(compare(args.upstream.resolve(), first, geom, phase_table, rounded, col_radius))
    print(json.dumps(result, indent=2))
