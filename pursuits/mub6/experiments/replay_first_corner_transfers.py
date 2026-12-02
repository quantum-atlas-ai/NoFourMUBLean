"""Replay the first T1 and T3 seed-boundary caps with the archived upstream Arb code.

Use the exact upstream requirements from a complete checkout, including proof/atlas.
No mocked certificate or angle grid is used. The verdicts are conditional on
the published chart and remainder theorems. This tool does not check Lean.
"""

import argparse
import gzip
import hashlib
import json
import os
import subprocess
import sys
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path

SOURCE = "827b48379bf52fc0272654afe54f682f7eb77036"
ARCHIVE = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"
FIRST = {"T1": (0, 8, 19, 501), "T3": (2346, 0, 44, 0)}


def check(source, fresh_edge_c1, lean_output):
    git = ["git", "-C", str(source)]
    if (
        subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        != SOURCE
    ):
        raise ValueError("unexpected upstream revision")
    subprocess.run(
        [*git, "diff", "--quiet", "HEAD", "--", "proof", "requirements.txt"], check=True
    )
    p = source / "proof/seed_atlas/results/seed_atlas_certificate.json.gz"
    if hashlib.sha256(p.read_bytes()).hexdigest() != ARCHIVE:
        raise ValueError("unexpected input digest")
    with gzip.open(p) as stream:
        raw = json.load(stream)
    # Keep the upstream predictor's NumPy BLAS calls single-threaded.
    for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[key] = "1"
    sys.path[:0] = [str(source / "proof/seed_atlas/cert"), str(source / "proof/atlas")]
    import cap_t3
    import caps
    import certify_seed_atlas as upstream
    import edgecert
    import patches
    import seedcert
    from first_corner_gram import lean_source, orientation_predictors, predictor_grams
    from flint import ctx

    grams = {}
    orientation = []
    ctx.prec = 224
    first = {}
    for src, seed in enumerate(raw["seeds"]):
        for pos, cap in enumerate(seed["caps"]["caps"]):
            group_id = cap["group_index"]
            group = seed["transfers"][group_id]
            kind = group["kind"]
            if kind in FIRST and kind not in first:
                first[kind] = (src, pos, group_id, group["target"])
        if len(first) == len(FIRST):
            break
    if first != FIRST:
        raise ValueError(f"input first locators changed: {first}")
    out = {
        "commit": SOURCE,
        "compressed_sha256": ARCHIVE,
        "precision_bits": 224,
        "caps": [],
    }
    for kind, (src, pos, group_id, dst) in first.items():
        seed = raw["seeds"][src]
        cap = seed["caps"]["caps"][pos]
        group = seed["transfers"][group_id]
        source_ball = seedcert.Ball(seed)
        c1 = seedcert.certify_c1(source_ball)
        if not c1["ok"]:
            raise ValueError((kind, src, "source envelope C1 failed", c1.get("reason")))
        model = patches.normal_form(source_ball, 224)
        # Re-derive the four corner phases as integer cross-ratios of the
        # conjugated phase matrix; check equality to the upstream operator.
        if group["g"] != "conj":
            raise ValueError("fixed pilots use conjugation")
        rr, cc = group["rows"], group["cols"]
        sparse = []
        expected = seedcert.corner_L(rr, cc) @ seedcert.g_matrix(group["g"])
        for ri in (1, 2):
            for ci in (1, 2):
                coefficients = {
                    6 * rr[0] + cc[0]: -1,
                    6 * rr[ri] + cc[ci]: -1,
                    6 * rr[ri] + cc[0]: 1,
                    6 * rr[0] + cc[ci]: 1,
                }
                if [coefficients.get(k, 0) for k in range(36)] != list(
                    expected[len(sparse)]
                ):
                    raise ValueError(
                        "integer corner map disagrees with the upstream operator"
                    )
                sparse.append(sorted(coefficients.items()))
        if kind == "T1":
            target = seedcert.Ball(raw["seeds"][dst])
            tr = patches.Transfer(model, target, group)
            verdict = caps.check_cap(model, tr, cap)
        else:
            if fresh_edge_c1:
                with redirect_stdout(sys.stderr):
                    upstream.run_edge_c1(raw, jobs=1)
                edge = raw["edge_c1"][dst]
                if not edge["ok"]:
                    raise ValueError(f"target edge C1e failed: {edge.get('reason')}")
                out["edge_c1"] = {
                    k: edge.get(k) for k in ("ok", "method", "n_cert", "f6", "graph")
                }
            tr = cap_t3.Transfer(
                model, edgecert.EdgeBall(raw["edge"][dst]), group, group_id
            )
            verdict = cap_t3.check_cap(model, tr, cap)
        if not verdict["ok"]:
            raise ValueError((kind, src, pos, verdict))
        local_grams = predictor_grams(kind, model, tr, cap)
        grams.update(local_grams)
        if kind == "T1":
            orientation = orientation_predictors(model, tr, cap)
            out["t1_side_predictors"] = [
                {
                    "side": name,
                    "budget": str(side["error"]),
                    "absolute_error_upper": side["total_error_upper"],
                    "rounding_upper": side["rounding_upper"],
                    "box_margin": str(side["margin"]),
                }
                for side, name in zip(
                    orientation, ("right", "transposed_lower"), strict=True
                )
            ]
        out["caps"].append(
            {
                "kind": kind,
                "source": src,
                "cap": pos,
                "group": group_id,
                "target": dst,
                "geometry": {k: group[k] for k in ("g", "rows", "cols", "wind")},
                "raw_cap": cap,
                "cap_height_fraction": str(
                    Fraction.from_float(float.fromhex(cap["h"]))
                ),
                "squared_norm_cap_normal": sum(x * x for x in cap["v"]),
                "corner_rows_sparse": sparse,
                "source_c1": {
                    k: c1[k] for k in ("method", "n_cert", "boxes") if k in c1
                },
                "source_stored_n": seed["n"],
                "source_stored_radius": seed["r"],
                "target_stored_radius": (raw["seeds"] if kind == "T1" else raw["edge"])[
                    dst
                ]["r"],
                "rational_predictors": {
                    key: {
                        "outputs": len(gram["predictor"]),
                        "budget": str(gram["budget"]),
                        "rounding_upper": gram["rounding_upper"],
                        "normalized_error_upper": gram["total_error_upper"],
                    }
                    for key, gram in local_grams.items()
                },
                "result": verdict,
            }
        )
        print(
            f"{kind} {src}:{pos} via group {group_id} to {dst}: {verdict['reason']}",
            file=sys.stderr,
            flush=True,
        )
    if lean_output:
        lean_output.write_text(lean_source(grams, orientation))
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    cli.add_argument(
        "--edge-c1",
        action="store_true",
        help="also replay the full prerequisite for the target edge",
    )
    cli.add_argument(
        "--lean-output",
        type=Path,
        help="write the three Gram and two signed-affine certificates",
    )
    args = cli.parse_args()
    print(
        json.dumps(
            check(args.checkout.resolve(), args.edge_c1, args.lean_output),
            indent=2,
            allow_nan=False,
        )
    )
