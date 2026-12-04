"""Retain the actual Stage C graph and the labelled terminal bins of one published seed."""

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from check_atlas_tangent_norms import CERT_DIR, EXPECTED_SHA256, UPSTREAM, read_atlas

DEN = 192


def pack(digits):
    return sum(int(d) * DEN**j for j, d in enumerate(digits))


def capture(root, index):
    root = root.resolve()
    head = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if head != UPSTREAM:
        raise ValueError("wrong upstream revision")
    subprocess.run(["git", "-C", str(root), "diff", "--exit-code", "HEAD", "--",
                    str(CERT_DIR), "proof/atlas/stagec.py"], check=True)
    sys.path.insert(0, str(root/CERT_DIR))
    import seedcert
    import stagec
    import numpy as np

    seed = read_atlas()[index]
    args = seedcert.stage_c_args(seedcert.Ball(seed))
    trace = {}
    raw = {}

    def profile(frame, event, result):
        code = frame.f_code
        if code is stagec.bins.__code__ and event == "return":
            kept, level = result
            if level != 96:
                raise ValueError("unexpected final subdivision")
            raw["bins"] = stagec._toint(kept)
        elif code is stagec.cluster.__code__ and event == "return":
            centers, radii = result
            raw["centers"], raw["radii"] = stagec._toint(centers), radii
        elif code is stagec.two_cliques.__code__ and event == "call":
            for name in ("O", "Ub"):
                raw[name] = [hex(sum(1 << int(i) for i in graph_row.nonzero()[0]))
                             for graph_row in frame.f_locals[name]]
            # All three source arrays are now bound. Avoid tracing the graph recursion.
            sys.setprofile(previous)

    previous = sys.getprofile()
    sys.setprofile(profile)
    try:
        result = stagec.stage_c(args["P"], args["rcol"], (args["T"], args["rH"], args["nN"]),
                                radius=args["radius"], rF=args["rF"], trace=trace)
    finally:
        sys.setprofile(previous)
    if not result["ok"] or stagec.DEN != DEN:
        raise ValueError("the original Stage C did not certify this seed")
    remaining = np.arange(len(raw["bins"]))
    owners = [-1] * len(remaining)
    labels = []
    threshold = Fraction.from_float(float(args["radius"]))**2 * (6 * DEN**2)
    max_score = threshold.numerator // threshold.denominator
    for l, (center, radius) in enumerate(zip(raw["centers"], raw["radii"])):
        if not np.array_equal(raw["bins"][remaining[0]], center):
            raise ValueError("original greedy center differs from the exact assignment")
        delta = (raw["bins"][remaining] - center + DEN//2) % DEN - DEN//2
        scores = 6 * (delta**2).sum(axis=1) - delta.sum(axis=1)**2
        take = scores <= max_score
        m = int(scores[take].max())
        n, d = float(radius).as_integer_ratio()
        r = Fraction(n,d)
        gap = 6 * DEN**2 * r**2 - m - 29
        if not (0 <= m and 0 < r < Fraction(1,10) and gap >= 0 and gap**2 >= 116 * m):
            raise ValueError("terminal-bin radius fails the exact two-square-root test")
        for i in remaining[take]:
            owners[int(i)] = l
        labels.append([pack(center), n, d, m])
        remaining = remaining[~take]
    if len(remaining) or any(i < 0 for i in owners):
        raise ValueError("some retained terminal bins have no enclosing label")
    return {"upstream": UPSTREAM, "atlas_sha256": EXPECTED_SHA256, "index": index,
            "den": DEN, "args_hex": {k:float(args[k]).hex() for k in ["rcol","rH","nN","rF","radius"]},
            "trace": trace, "result": {k:v for k,v in result.items() if k != "t"},
            "labels": labels, "terminal_bins": [[pack(b),l] for b,l in zip(raw["bins"], owners)],
            "O_hex": raw["O"], "U_hex": raw["Ub"]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--seed", type=int, default=0)
    a = p.parse_args()
    if not 0 <= a.seed < 2775:
        p.error("seed outside the atlas")
    obj = capture(a.checkout, a.seed)
    txt = (json.dumps(obj, sort_keys=True, separators=(",", ":"))+"\n").encode("ascii")
    with a.output.open("wb") as f, gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=0) as z:
        z.write(txt)
    print(obj["result"], "sha256", hashlib.sha256(a.output.read_bytes()).hexdigest())
