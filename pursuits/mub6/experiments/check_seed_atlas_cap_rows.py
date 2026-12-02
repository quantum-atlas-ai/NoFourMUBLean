"""Match the concrete Lean input rows against the published full phase atlas."""

import argparse
import gzip
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
ATLAS = ROOT / "pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz"
MODULE = ROOT / "QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCapBounds.lean"
EXPECTED_SHA256 = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"


def decode_dyadic(token: str) -> Fraction:
    """Read the signed hexadecimal significand and binary exponent as integers."""
    significand, exponent = token.split("p")
    whole, digits = significand.split(".")
    return Fraction(int(whole + digits, 16), 16 ** len(digits)) * Fraction(2) ** int(exponent)


def check_binding(atlas: Path, module: Path) -> None:
    compressed = atlas.read_bytes()
    if hashlib.sha256(compressed).hexdigest() != EXPECTED_SHA256:
        raise ValueError("unexpected upstream certificate SHA-256")
    source = json.loads(gzip.decompress(compressed))
    seeds = source["seeds"]
    if len(seeds) != 2775 or len(source["edge"]) != 1:
        raise ValueError("unexpected pinned atlas dimensions")
    lean = module.read_text()
    groups = re.findall(r"def seed(\d+)Caps : List Cap :=\s*\[(.*?)\]", lean, re.S)
    if [int(i) for i, _ in groups] != [2747, 2762, 2763, 2772]:
        raise ValueError("unexpected list of covered seed indices")
    for index, block in groups:
        actual = [list(map(int, row.split(","))) for row in re.findall(r"⟨([^⟩]*)⟩", block)]
        expected = []
        for cap in seeds[int(index)]["caps"]["caps"]:
            height = decode_dyadic(cap["h"])
            expected.append([*cap["v"], height.numerator, height.denominator])
        if actual != expected:
            raise ValueError(f"seed {index}: Lean cap inequalities differ from upstream")
        print(f"seed {index}: {len(actual)} exact cap normals and dyadic heights match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas", type=Path, default=ATLAS)
    parser.add_argument("--module", type=Path, default=MODULE)
    args = parser.parse_args()
    check_binding(args.atlas, args.module)
