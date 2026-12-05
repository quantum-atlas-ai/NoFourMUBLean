"""Replay the frozen normal Gram rank inputs for all 97 original Fourier seeds."""

import argparse
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from pathlib import Path

from atlas_affine_transfers import ARCHIVE_SHA, read_atlas
from export_wholeball_stored_jacobian import D, SCALE, data

JACOBIAN_SCALE = 16
LEFT_DENOMINATOR = 16384


def verify_traces(angles, traces):
    for angle in angles:
        first, last, coarse = traces[angle]
        x = angle / 2**16
        if abs(x) > 1:
            raise ValueError("short trace argument outside its initial interval")
        taylor = (1 - x**2/2, x - x**3/6)
        tails = (abs(x)**4 * Q(5, 96), abs(x)**5 / 100)
        for a, b, rem in zip(first, taylor, tails, strict=True):
            if rem + abs(b - Q(a, D)) + Q(2, D) > Q(1, 2**48):
                raise ValueError("short trace fails its exact initial remainder bound")
        for a, b in zip(last, coarse, strict=True):
            if abs(Q(a, D) - Q(b, SCALE)) > Q(1, SCALE):
                raise ValueError("short trace fails its coarse rounding check")


def gram_input(seed, raw):
    _, _, angles, unique, traces, bare, left = data(raw, jacobian_scale=JACOBIAN_SCALE,
                                                  left_denominator=LEFT_DENOMINATOR)
    verify_traces(unique, traces)
    denom = 6 * SCALE * LEFT_DENOMINATOR
    products = [[sum(a*b*JACOBIAN_SCALE for a,b in zip(row,col,strict=True))
                 for col in zip(*bare, strict=True)] for row in left]
    defect = max(sum(abs((i == j)*denom - x) for j,x in enumerate(row))
                 for i,row in enumerate(products))
    left_size = max(sum(map(abs, row)) for row in left)
    if 3*defect > denom or left_size > 5*LEFT_DENOMINATOR:
        raise ValueError(f"seed {seed} fails the exact rank preconditioner bounds")
    witness = {"angle_table": [[str(a) for a in row] for row in angles],
               "traces": [(str(a), traces[a]) for a in unique], "bare": bare, "left": left}
    return {"seed": seed, "angle_count": len(unique),
            "preconditioner_defect": str(Q(defect, denom)),
            "left_row_sum": str(Q(left_size, LEFT_DENOMINATOR)),
            "witness_sha256": sha256(json.dumps(witness, sort_keys=True,
                                                separators=(",", ":")).encode()).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("atlas", type=Path)
    parser.add_argument("center_inventory", type=Path)
    args = parser.parse_args()
    atlas = read_atlas(args.atlas)["seeds"]
    inventory_bytes = args.center_inventory.read_bytes()
    inventory = json.loads(gzip.decompress(inventory_bytes))
    seeds = [seed for seed, _, _ in inventory["records"]]
    if len(seeds) != 97 or seeds != sorted(set(seeds)) or inventory["original_atlas_sha256"] != ARCHIVE_SHA:
        raise ValueError("expected all distinct original Fourier seeds in their released order")
    results = [gram_input(seed, atlas[seed]) for seed in seeds]
    maxima = {}
    for metric in ("preconditioner_defect", "left_row_sum"):
        largest = max(results, key=lambda item: Q(item[metric]))
        maxima[metric] = {"seed": largest["seed"], "value": largest[metric]}
    print(json.dumps({"atlas_sha256": ARCHIVE_SHA, "inventory_sha256": sha256(inventory_bytes).hexdigest(),
                      "kernel_verified": False, "record_count": len(results),
                      "total_distinct_angles_by_seed": sum(item["angle_count"] for item in results),
                      "maxima": maxima, "records": results}, indent=2))


if __name__ == "__main__":
    main()
