"""Check the tighter original side boxes used to construct the Fourier Hadamard germs."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from capture_atlas_center_sides import rational, verify_arithmetic
from export_atlas_center_records import retained_records
from export_fourier_seed_enclosures import NOTES
from export_fourier_wholeball_scalar_rows import published_indices


def check():
    archive = NOTES / "phase-atlas-fourier-centers.jsonl.gz"
    manifest = NOTES / "phase-atlas-all-center-witnesses-manifest.json.gz"
    expected = published_indices()
    entries = list(retained_records(archive, manifest))
    if [record["seed_index"] for record, _ in entries] != expected:
        raise ValueError("center records do not match the released Fourier indices")
    ratios = {}
    rows = {}
    for record, digest in entries:
        index = record["seed_index"]
        if record["source_orientation"] != 1:
            raise ValueError(f"unexpected published orientation for seed {index}")
        bounds = {}
        for side in record["sides"]:
            name = side["side"]
            if name in bounds:
                raise ValueError(f"repeated {name} side for seed {index}")
            verify_arithmetic(side)
            radius, displacement, contraction = (
                rational(side[key]) for key in ("epsilon", "b_bound", "q_bound")
            )
            if radius <= 0 or displacement < 0 or contraction < 0:
                raise ValueError(f"invalid root parameters for seed {index}, {name}")
            ratio = contraction + 2 * displacement / radius
            if ratio >= 1:
                raise ValueError(f"the half-radius self-map bound failed for seed {index}, {name}")
            ratios[index, name] = ratio
            bounds[name] = str(ratio)
        if set(bounds) != {"horizontal", "vertical"}:
            raise ValueError(f"missing horizontal or vertical side for seed {index}")
        rows[str(index)] = {"center_line_sha256": digest, "strict_side_radius_ratios": bounds}
    worst = max(ratios, key=ratios.__getitem__)
    scale = 10**8
    ceiling = (ratios[worst] * scale).__ceil__()
    return {
        "scope": "Exact rational preflight for the tightened half-radius root box used by SideGerm.germ_in_tube.",
        "center_archive_sha256": sha256(archive.read_bytes()).hexdigest(),
        "seed_count": len(entries),
        "side_count": len(ratios),
        "worst_case": {"seed": worst[0], "side": worst[1], "ratio_upper_bound": str(Fraction(ceiling, scale))},
        "records": rows,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    arguments = parser.parse_args()
    arguments.output.write_text(json.dumps(check(), indent=2) + "\n")
