"""Generate the other three Group00 certified operator boxes from released data."""

from hashlib import sha256
import json
from pathlib import Path
import sys

from continue_proofs_dec03 import t
from prepare_group00_projected_lean import emit

PURSUIT = t.parent / "mub6-fourier-sc175-20261204/pursuits/mub6"
PILOT = t / "group00-geometry-qa/MUB6Joint/PilotBox"
sys.path.insert(0, str(PURSUIT / "experiments"))
import check_fourier_group00_tangent as tangent
import check_fourier_group00_quadratic as quad

NAMES = {
    "cubic_residual": "Cubic",
    "quartic_residual": "Quartic",
    "mixed_derivative": "Mixed",
    "normal_derivative": "Normal",
    "quadratic_derivative": "QJac",
}


def digest(obj):
    return sha256(json.dumps(obj, separators=(",", ":")).encode()).hexdigest()


def source_boxes(seed, specification, atlas, normal, deltas, tangent_data):
    certificate = json.loads((t / f"group00-projected-spectral-factors-{seed}.json").read_bytes())
    assert certificate["seed"] == seed
    assert certificate["quadratic_receipt_sha256"] == tangent.sha(quad.RECEIPT)
    assert certificate["tangent_receipt_sha256"] == tangent.sha(tangent.RECEIPT)
    tensors = certificate["tensors"]
    captured = {}
    interval_operator = quad.interval_operator

    def read_box(mid, width, scale, cap):
        label = list(NAMES)[len(captured)]
        witnesses = tensors[label]
        assert scale == witnesses["midpoint_scale"]
        assert digest(mid) == witnesses["midpoint_numerators_sha256"]
        assert digest(width) == witnesses["box_width_numerators_sha256"]
        captured[label] = {**witnesses, "midpoint_numerators": mid, "box_width_numerators": width}
        return interval_operator(mid, width, scale, cap)

    try:
        quad.interval_operator = read_box
        exact = quad.calc_one(seed, tangent_data, atlas, deltas, normal, specification)
        assert exact == specification and captured.keys() == NAMES.keys()
    finally:
        quad.interval_operator = interval_operator
    return captured


def stage(seeds):
    published = json.loads(quad.RECEIPT.read_bytes())["seeds"]
    tangent_frames = json.loads(tangent.RECEIPT.read_bytes())["seeds"]
    atlas = tangent.read_atlas()
    normal, vectors = quad.scaled_columns(tangent.read_normal_columns(
        tangent.MUB6 / "SeedAtlasFrozenFrameData.lean",
        tangent.MUB6 / "SeedAtlasFrozenBasisData.lean",
    ))
    deltas = quad.delta_columns(vectors)
    for seed in seeds:
        boxes = source_boxes(seed, published[str(seed)], atlas, normal, deltas, tangent_frames[str(seed)])
        for label, suffix in NAMES.items():
            if suffix == "Normal":
                # The direct normal-displacement estimate removes this tensor from the
                # original-ball proof. The replay still checks its provenance above.
                continue
            name = f"Projected{suffix}{seed}"
            output = emit(boxes[label], name)
            path = PILOT / f"{name}.lean"
            if path.is_file():
                assert path.read_text() == output, name
            else:
                with path.open("x") as file:
                    file.write(output)
            print(seed, label, boxes[label]["full_box_upper"], sha256(output.encode()).hexdigest(), flush=True)


if __name__ == "__main__":
    stage((2346, 2569, 2598, 2634))
