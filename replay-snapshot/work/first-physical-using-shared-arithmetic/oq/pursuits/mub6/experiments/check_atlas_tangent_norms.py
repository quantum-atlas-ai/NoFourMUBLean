"""Capture the original seed tangential norm bounds and replay every Gram inequality as integers."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256

UPSTREAM = "827b48379bf52fc0272654afe54f682f7eb77036"
CERT_DIR = Path("proof/seed_atlas/cert")


def scaled_integers(row, bounds):
    pairs = [float.fromhex(s).as_integer_ratio() for s in [*row["U"], *bounds]]
    if len(pairs) != 146:
        raise ValueError("expected 36 rows of four coefficients and two bounds")
    scale = max(d for _, d in pairs)
    nums = [n * (scale // d) for n, d in pairs]
    return scale, [nums[i:i+4] for i in range(0, 144, 4)], nums[144], nums[145]


def gram_gap_positive(rows, bound):
    if bound < 0:
        return False
    gap = [[(bound**2 if i == j else 0) - sum(x[i]*x[j] for x in rows)
            for j in range(4)] for i in range(4)]
    while gap:
        pivot = gap[0][0]
        if pivot <= 0:
            return False
        gap = [[pivot * gap[i][j] - gap[i][0] * gap[0][j]
                for j in range(1, len(gap))] for i in range(1, len(gap))]
    return True


def read_atlas():
    content = ATLAS.read_bytes()
    if hashlib.sha256(content).hexdigest() != EXPECTED_SHA256:
        raise ValueError("unexpected seed atlas")
    return json.loads(gzip.decompress(content))["seeds"]


def capture(seeds, root):
    root = root.resolve()
    head = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if head != UPSTREAM:
        raise ValueError("wrong NoFourMUBS revision")
    subprocess.run(["git", "-C", str(root), "diff", "--exit-code", "HEAD", "--",
                    str(CERT_DIR)], check=True)
    sys.path.insert(0, str(root/CERT_DIR))
    import seedcert
    import numpy as np

    bounds = []
    for row in seeds:
        u = np.array([float.fromhex(v) for v in row["U"]]).reshape(36, 4)
        t = max(seedcert.opnorm_up(u[j::6]) for j in range(6))
        bounds.append([float(t).hex(), float(seedcert.opnorm_up(u)).hex()])
    return {"atlas_sha256": EXPECTED_SHA256, "upstream": UPSTREAM, "bounds": bounds}


def check(seeds, obj):
    bounds = obj["bounds"]
    if (obj["atlas_sha256"] != EXPECTED_SHA256 or obj["upstream"] != UPSTREAM
            or len(seeds) != len(bounds) or len(seeds) != 2775):
        raise ValueError("seed identities or number differ")
    for i, (seed, pair) in enumerate(zip(seeds, bounds)):
        _, rows, t, lam = scaled_integers(seed, pair)
        for j in range(6):
            if not gram_gap_positive(rows[j::6], t):
                raise ValueError(f"failed source column {j} in seed {i}")
        if not gram_gap_positive(rows, lam):
            raise ValueError(f"failed full frame in seed {i}")
    print(f"{len(seeds)} seeds, {7*len(seeds)} exact positive Gram gaps")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("bounds", type=Path)
    p.add_argument("--capture", type=Path, metavar="PINNED_SOURCE")
    a = p.parse_args()
    seeds = read_atlas()
    if a.capture:
        obj = capture(seeds, a.capture)
        check(seeds, obj)
        with a.bounds.open("wb") as f, gzip.GzipFile(fileobj=f, filename="", mode="wb", mtime=0) as z:
            z.write((json.dumps(obj, sort_keys=True, separators=(",", ":"))+"\n").encode("ascii"))
    else:
        with gzip.open(a.bounds, "rt") as f:
            check(seeds, json.load(f))


if __name__ == "__main__":
    main()
