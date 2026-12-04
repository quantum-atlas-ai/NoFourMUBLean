"""Check the all-direction tensor and jet budgets of original seed 2346, Cap001.

The exported tensors store the 21 output coordinates in each tensor column.
The target readout stores its four rows in ordinary matrix order.
"""

import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re

COLUMN_COUNTS = {
    "cubic_residual": 64,
    "quartic_residual": 256,
    "mixed_derivative": 84,
    "normal_derivative": 441,
    "quadratic_derivative": 336,
}


def require_grid(grid, rows, columns, label):
    if len(grid) != rows or any(len(row) != columns for row in grid):
        raise ValueError(f"{label} must have dimensions {rows} × {columns}")
    if any(type(value) is not int for row in grid for value in row):
        raise ValueError(f"{label} must contain exact integers")


def tensor_mass(tensor, label, readout, readout_den):
    """Return the squared Frobenius mass after the signed target readout."""
    count = COLUMN_COUNTS[label]
    mid = tensor["midpoint_numerators"]
    width = tensor["box_width_numerators"]
    require_grid(mid, count, 21, f"{label} midpoint columns")
    require_grid(width, count, 21, f"{label} outward width columns")
    if any(value < 0 for col in width for value in col):
        raise ValueError(f"{label} contains a negative outward width")
    scale = tensor["midpoint_scale"]
    if type(scale) is not int or scale <= 0:
        raise ValueError(f"{label} has an invalid common denominator")
    den = scale * readout_den

    mass = 0
    for row in readout:
        for center, radius in zip(mid, width, strict=True):
            weighted_center = sum(a * b for a, b in zip(row, center, strict=True))
            weighted_radius = sum(abs(a) * b for a, b in zip(row, radius, strict=True))
            mass += (abs(weighted_center) + weighted_radius) ** 2
    upper = isqrt(mass) // den
    if mass > (upper * den) ** 2:
        upper += 1
    return Q(mass, den**2), upper


def jet_budget(radius, bounds):
    """Apply the direct Gram expansions with the all-direction tensor bounds."""
    horizontal, normal = 1 + Q(1, 10**8), 1 + Q(1, 10**10)
    curvature = normal * Q(990943, 65536)
    speed = horizontal + curvature * radius
    shift = horizontal * radius + curvature * radius**2 / 2
    phase_map, normal_map, gram_map = 1913, 1563, 677
    j0 = normal_map * (radius / 65536 + 3 * radius**2 / (2 * 65536))
    j0 += bounds["cubic_residual"] * radius**3 / 6
    j0 += bounds["quartic_residual"] * radius**4 / 24
    j0 += gram_map * (70 * speed**3 * curvature + 10 * speed**5 + 75 * curvature**2 * speed) * radius**5 / 120
    j1 = Q(normal_map, 2048) + bounds["mixed_derivative"] * radius
    j1 += bounds["quadratic_derivative"] * radius**2 / 2
    j1 += gram_map * normal * (7 * speed**3 + 15 * speed * curvature) * radius**3 / 6
    j2 = bounds["normal_derivative"] + 5 * gram_map * normal**2 * shift
    j3 = 5 * gram_map * normal**3
    ceilings = (Q(3, 125), Q(533, 20), Q(2278), Q(3386))
    if any(value > bound for value, bound in zip((j0, j1, j2, j3), ceilings, strict=True)):
        raise ValueError("a rounded jet bound is too small")

    tau = Q(59, 50000)
    correction = ceilings[0] + ceilings[1] * tau + ceilings[2] * tau**2 / 2 + ceilings[3] * tau**3 / 6
    if correction > Q(21450745506647, 375000000000000):
        raise ValueError("the rounded jets exceed the normal correction allowance")
    margin = 1 - Q(15, 16) - correction - Q(phase_map, 480000)
    if margin <= Q(1, 1000):
        raise ValueError("the resulting transfer margin is too small")
    return ceilings, tau, correction, margin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tensors", type=Path)
    parser.add_argument("readout", type=Path)
    parser.add_argument("group00_lean", type=Path)
    args = parser.parse_args()
    tensor_bytes, readout_bytes, seed_bytes = (path.read_bytes() for path in
                                              (args.tensors, args.readout, args.group00_lean))
    tensors = json.loads(tensor_bytes)["tensors"]
    data = json.loads(readout_bytes)
    if (data["source"], data["cap"], data["target"]) != (2346, 1, 2711):
        raise ValueError("unexpected source cap or target chart")
    readout = data["normal"]
    require_grid(readout, 4, 21, "target readout rows")
    if type(data["normal_den"]) is not int or data["normal_den"] <= 0:
        raise ValueError("invalid target readout denominator")
    match = re.search(r"def seed2346 : Witness where\n(?:(?!\ndef ).)*?\n  radius := \((\d+/\d+)\)",
                      seed_bytes.decode(), re.S)
    if not match:
        raise ValueError("cannot read the original radius of seed 2346")
    radius = Q(match[1])
    masses = {label: tensor_mass(tensors[label], label, readout, data["normal_den"])
              for label in COLUMN_COUNTS}
    bounds = {label: upper for label, (_, upper) in masses.items()}
    ceilings, tau, correction, margin = jet_budget(radius, bounds)
    report = {
        "source_seed": data["source"],
        "source_cap": data["cap"],
        "target_seed": data["target"],
        "source_sha256": {"tensor_columns": sha256(tensor_bytes).hexdigest(),
                          "target_readout": sha256(readout_bytes).hexdigest(),
                          "original_radius": sha256(seed_bytes).hexdigest()},
        "all_direction_frobenius_upper": bounds,
        "all_direction_frobenius_squared": {label: str(mass) for label, (mass, _) in masses.items()},
        "jet_upper": list(map(str, ceilings)),
        "assumed_normal_radius": str(tau),
        "normal_correction_upper": str(correction),
        "remaining_strict_margin": str(margin),
        "assumed_inputs": [
            "original phase, normal, and Gram readout norm bounds",
            "original center, predictor and unweighted posterior estimates",
            "binding of the entire exported tensor boxes to the physical derivatives",
        ],
        "kernel_verified": False,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
