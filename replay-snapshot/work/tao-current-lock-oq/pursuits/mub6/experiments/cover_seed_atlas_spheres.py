"""Cover real phase-sphere boundaries by dyadic cube faces and the published caps."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import gzip
import hashlib
from itertools import product
import json
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256, decode_dyadic


@dataclass(frozen=True)
class Cap:
    normal: tuple
    numerator: int
    denominator: int

    def contains_ray(self, v, norm_sq):
        dot = sum(x * y for x, y in zip(self.normal, v)) * self.denominator
        return dot >= 0 and dot * dot >= self.numerator**2 * norm_sq


def load_cert(path):
    compressed = path.read_bytes()
    if hashlib.sha256(compressed).hexdigest() != EXPECTED_SHA256:
        raise ValueError("unexpected atlas certificate SHA-256")
    return json.loads(gzip.decompress(compressed))


def read_caps(record):
    result = []
    for row in record["caps"]["caps"]:
        h = row["h"]
        height = decode_dyadic(h) if isinstance(h, str) else h
        if height <= 0:
            raise ValueError("a positive height is required for convexity")
        result.append(Cap(tuple(row["v"]), height.numerator, height.denominator))
    return result


BITS = list(product(range(2), repeat=3))


class Inconclusive(Exception):
    pass


def certify(caps, max_depth, max_nodes):
    """Return one cap index per leaf of a complete dyadic partition of each face."""
    nodes = leaves = depth_reached = 0

    @lru_cache(maxsize=200000)
    def cap_mask(ray):
        norm_sq = sum(x * x for x in ray)
        return sum(1 << i for i, c in enumerate(caps) if c.contains_ray(ray, norm_sq))

    def cover(axis, sign, ix, depth):
        nonlocal nodes, leaves, depth_reached
        nodes += 1
        if nodes > max_nodes:
            raise Inconclusive(f"exceeded {max_nodes} nodes")
        depth_reached = max(depth_reached, depth)
        den = 2**depth
        common = (1 << len(caps)) - 1
        for corner in BITS:
            ray = [2 * (i + b) - den for i, b in zip(ix, corner)]
            ray.insert(axis, sign * den)
            common &= cap_mask(tuple(ray))
            if not common:
                break
        if common:
            leaves += 1
            return (common & -common).bit_length() - 1
        if depth == max_depth:
            raise Inconclusive(f"unresolved face {(axis, sign)} cube {ix} at depth {depth}")
        return [cover(axis, sign, tuple(2 * i + b for i, b in zip(ix, bits)), depth + 1)
                for bits in BITS]

    trees = [cover(a, sign, (0, 0, 0), 0) for a in range(4) for sign in (-1, 1)]
    return trees, {"nodes": nodes, "leaves": leaves, "depth": depth_reached}


def verify(caps, trees):
    """Check an externally given tree without reusing the cap selection algorithm."""
    if len(trees) != 8:
        raise ValueError("all eight cube faces are required")

    def check(axis, sign, center, half, node):
        if type(node) is int:
            if not 0 <= node < len(caps):
                raise ValueError("invalid cap index")
            for signs in product((-1, 1), repeat=3):
                ray = [x + half * y for x, y in zip(center, signs)]
                ray.insert(axis, sign)
                den = max(x.denominator for x in ray)
                nums = [int(x * den) for x in ray]
                if not caps[node].contains_ray(nums, sum(x*x for x in nums)):
                    raise ValueError(f"cap {node} misses cube vertex {ray}")
            return
        if not isinstance(node, list) or len(node) != 8:
            raise ValueError("an internal node needs all eight children")
        for signs, child in zip(product((-1, 1), repeat=3), node):
            check(axis, sign, [x + half*y/2 for x, y in zip(center, signs)], half/2, child)

    for (axis, sign), tree in zip(product(range(4), (-1, 1)), trees):
        check(axis, sign, [Fraction(0)] * 3, Fraction(1), tree)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--seed", type=int, nargs="+")
    mode.add_argument("--verify", type=Path, help="check previously emitted trees")
    p.add_argument("--max-depth", type=int, default=15)
    p.add_argument("--max-nodes", type=int, default=40000)
    p.add_argument("--write", type=Path, help="save complete trees as JSON")
    args = p.parse_args()
    atlas = load_cert(ATLAS)
    if args.verify:
        records = json.loads(args.verify.read_text())
        if not isinstance(records, dict) or not records:
            p.error("a non-empty object mapping seed indices to trees is required")
        for key, trees in records.items():
            seed = int(key)
            if not 0 <= seed < len(atlas["seeds"]):
                p.error(f"seed out of range: {seed}")
            verify(read_caps(atlas["seeds"][seed]), trees)
            print(f"seed {seed}: verified eight complete facet trees", flush=True)
        return
    output = {}
    for seed in args.seed:
        if not 0 <= seed < len(atlas["seeds"]):
            p.error(f"seed out of range: {seed}")
        caps = read_caps(atlas["seeds"][seed])
        try:
            trees, stats = certify(caps, args.max_depth, args.max_nodes)
        except Inconclusive as e:
            print(json.dumps({"seed": seed, "result": "inconclusive", "reason": str(e)}), flush=True)
            continue
        verify(caps, trees)
        output[str(seed)] = trees
        print(json.dumps({"seed": seed, "result": "covered", **stats}), flush=True)
    if args.write:
        args.write.write_text(json.dumps(output, separators=(",", ":")) + "\n")
    if len(output) != len(set(args.seed)):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
