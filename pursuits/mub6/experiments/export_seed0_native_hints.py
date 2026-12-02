"""Merge checked fallback directions and physical label indices into the source binL stream."""

import argparse
from collections import Counter
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys

import numpy as np

from check_atlas_tangent_norms import read_atlas
from check_seed0_hinted_cover import GEOMETRY, Labels, UPSTREAM, pack, physical_parameters
from export_first_hc1_input_check import released_record_inputs
from export_seed0_hinted_labels import DIGEST


def load_slabs(directory):
    slabs = {}
    digest = hashlib.sha256()
    for a, b in itertools.product(range(12), repeat=2):
        data = (directory / f"slab-{a:02}-{b:02}.json").read_bytes()
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
        hints, items = json.loads(data)
        slabs[a, b] = hints, dict(items)
    if digest.hexdigest() != DIGEST:
        raise ValueError("different input witness streams")
    return slabs


def rewrite(cd, slab, stored, refined, labels, g):
    """Follow the same depth-first CT traversal and replace the terminal hint at its consumed position."""
    stream, leaves = stored
    result = stream.copy()
    seen = set()
    counts = Counter()
    pos = 0
    par, tc, t2, w0 = (cd[k] for k in ("par", "tc", "t2", "W0"))

    def visit(depth, nodes):
        nonlocal pos
        rows = [w0] + [n[1] for n in nodes]
        acc = [sum(column) for column in zip(*rows)]
        if g.KB.reject(par, depth, acc):
            counts["direct"] += 1
            return
        cursor = pos
        h = stream[cursor]
        pos += 1
        info = None
        if h % 4 in (1, 2):
            info = g.KT2.bin_data(par, tc, rows)
            if g.KL2.tang2(par, t2, depth, h, info):
                counts["scalar" if h % 4 == 1 else "linear"] += 1
                return
        if depth:
            counts["subdivided_in_tree"] += 1
            for children in itertools.product(*[(n[2], n[3]) for n in nodes]):
                visit(depth - 1, children)
            return
        ticks = np.array([n[0] for n in nodes], dtype=np.int64)
        code = pack(ticks)
        owner = leaves[code]
        if code in seen:
            raise ValueError("terminal address reached twice")
        seen.add(code)
        if isinstance(owner, dict):
            candidate = owner["tangent"]
            if info is None:
                info = g.KT2.bin_data(par, tc, rows)
            if candidate % 4 != 2 or not g.KL2.tang2(par, t2, 0, candidate, info):
                raise ValueError(f"failed additional tangent comparison at {code}")
            result[cursor] = candidate
            counts["extra_linear"] += 1
        else:
            labels.check_tree(ticks, owner)
            if type(owner) is int:
                index = owner
                counts["label"] += 1
            else:
                index = 741 + refined[code]
                counts["refined"] += 1
            result[cursor] = 4*index + 3

    a, b = slab
    roots = cd["R5"]
    for tail in itertools.product(*roots[2:]):
        visit(3, (roots[0][a], roots[1][b], *tail))
    if pos != len(result) or seen != leaves.keys():
        raise ValueError(f"unconsumed hints or terminal assignments in {slab}")
    return result, counts


def export(upstream, directory, output):
    if subprocess.check_output(["git", "-C", upstream, "rev-parse", "HEAD"], text=True).strip() != UPSTREAM:
        raise ValueError("unexpected NoFourMUBS release")
    subprocess.run(["git", "-C", upstream, "diff", "--quiet", "HEAD", "--", "kernel_atlas/generators", "proof/atlas"], check=True)
    sys.path.insert(0, str(upstream / "kernel_atlas/generators"))
    import seed_stagec as g

    slabs = load_slabs(directory)
    refined = sorted(u for _, leaves in slabs.values() for u, v in leaves.items() if isinstance(v, list))
    if len(refined) != len(set(refined)) or len(refined) != 14:
        raise ValueError("wrong refinement catalogue")
    index = {u: j for j, u in enumerate(refined)}
    _, args = released_record_inputs()
    cd = physical_parameters(g, read_atlas()[0], args, None)
    with gzip.open(GEOMETRY, "rt") as f:
        labels = Labels(json.load(f)["labels"])
    output.mkdir(parents=True, exist_ok=True)
    totals = Counter()
    digest = hashlib.sha256()
    for (a, b), stored in slabs.items():
        stream, counts = rewrite(cd, (a, b), stored, index, labels, g)
        data = json.dumps(stream, separators=(",", ":")).encode()
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
        (output / f"native-{a:02}-{b:02}.json").write_bytes(data)
        totals.update(counts)
    return {"slabs": len(slabs), "decisions": dict(totals), "native_stream_sha256": digest.hexdigest()}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("upstream", type=Path)
    ap.add_argument("directory", type=Path, help="saved witnesses from check_seed0_hinted_cover.py")
    ap.add_argument("output", type=Path)
    opts = ap.parse_args()
    print(json.dumps(export(opts.upstream.resolve(), opts.directory, opts.output), indent=2))
