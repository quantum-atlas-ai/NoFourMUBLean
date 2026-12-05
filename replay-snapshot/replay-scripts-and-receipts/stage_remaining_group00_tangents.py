"""Materialize the remaining Group00 tangent witnesses from the pinned released tables.

The interval arithmetic here only supplies exact integer candidates. Each emitted
Lean module checks its candidate and audits the resulting theorem dependencies.
"""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import math
import re
import sys

ROOT = Path(__file__).resolve().parent
PURSUIT = ROOT.parent / "mub6-fourier-sc175-20261204/pursuits/mub6"
PROJECT = ROOT / "group00-geometry-qa"
PILOT = PROJECT / "MUB6Joint/PilotBox"
sys.path.insert(0, str(PURSUIT / "experiments"))
import check_fourier_group00_tangent as tangent


def candidates(seed, record, normal_columns):
    center = tangent.JOINT / f"PilotBox/Seed{seed}.lean"
    assert sha256(center.read_bytes()).hexdigest() == record["center_module_sha256"]
    center_box = tangent.read_centers(center)
    deriv = [tangent.gram_derivative(col, center_box) for col in normal_columns]
    inverse = record["left_inverse_numerators"]
    assert len(inverse) == 21 and all(len(row) == 30 for row in inverse)
    caps = []
    for i, row in enumerate(inverse):
        weights = [Fraction(num, tangent.PROPOSAL_SCALE) for num in row]
        total = Fraction(0)
        for j, (mid, rad) in enumerate(deriv):
            displacement = Fraction(i == j) - sum(w * x for w, x in zip(weights, mid, strict=True))
            width = sum(abs(w) * x for w, x in zip(weights, rad, strict=True))
            total += (abs(displacement) + width) ** 2
        caps.append(math.ceil(total * 2**40))
    assert sum(caps) * 2048**2 <= 2**40
    return inverse, caps


def emit():
    normal_columns = tangent.read_normal_columns(
        tangent.MUB6 / "SeedAtlasFrozenFrameData.lean",
        tangent.MUB6 / "SeedAtlasFrozenBasisData.lean",
    )
    receipt = json.loads(tangent.RECEIPT.read_bytes())
    assert receipt["left_inverse_denominator"] == tangent.PROPOSAL_SCALE
    records = receipt["seeds"]
    arithmetic = (PILOT / "TangentArithmetic2346.lean").read_text()
    control = (PILOT / "TangentControl2346.lean").read_text()
    for seed in (2346, 2569, 2598, 2634):
        inverse, caps = candidates(seed, records[str(seed)], normal_columns)
        matrix = ",\n    ".join("![" + ", ".join(map(str, row)) + "]" for row in inverse)
        lean_caps = ", ".join(map(str, caps))
        new, count = re.subn(
            r"(def inverse : Inverse := Matrix.of !\[\n    ).*?(\]\n\n/-- Squared Frobenius)",
            lambda m: m[1] + matrix + m[2],
            re.sub(r"(?<=[A-Za-z])2346(?=\b|_)", str(seed), arithmetic),
            count=1,
            flags=re.S,
        )
        assert count == 1
        new, count = re.subn(
            r"(def caps : Fin 21 → ℤ := !\[).*?(\])",
            lambda m: m[1] + lean_caps + m[2],
            new,
            count=1,
        )
        assert count == 1
        if seed == 2346:
            assert new == arithmetic, "the replay must reproduce the checked seed 2346 exactly"
        else:
            (PILOT / f"TangentArithmetic{seed}.lean").write_text(new)
            control_source = re.sub(r"(?<=[A-Za-z])2346(?=\b|_)", str(seed), control)
            (PILOT / f"TangentControl{seed}.lean").write_text(control_source)
        print(seed, sum(caps), 2**40 // 2048**2, flush=True)


if __name__ == "__main__":
    emit()
