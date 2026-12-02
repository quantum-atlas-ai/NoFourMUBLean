"""Generate Lean checks of the first released C1 inputs and the rounded Stage C geometry."""
import argparse
from pathlib import Path
from fractions import Fraction
import gzip
import hashlib
import json

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256, decode_dyadic
from cover_seed_atlas_spheres import load_cert


def literal(value):
    """Translate a hexadecimal dyadic to Lean's exact rational syntax."""
    q = value if isinstance(value, Fraction) else decode_dyadic(value)
    return f"({q.numerator} / {q.denominator} : ℚ)"


def array(values, shape):
    """Render a row-major array and require all declared dimensions to match."""
    if not shape:
        if len(values) != 1:
            raise ValueError("incorrect number of entries in released tensor")
        return literal(values[0])
    size, *rest = shape
    if len(values) % size:
        raise ValueError("incorrect dimension in released tensor")
    stride = len(values) // size
    return "![" + ",\n".join(array(values[i*stride:(i+1)*stride], rest) for i in range(size)) + "]"


def released_centers(values):
    """Round P divided by binary64 two-pi to nearest normal binary64, using exact integers."""
    two_pi = decode_dyadic("0x1.921fb54442d18p+2")
    result = []
    for token in values:
        q = decode_dyadic(token) / two_pi
        if not q:
            result.append(Fraction(0))
            continue
        exponent = abs(q.numerator).bit_length() - q.denominator.bit_length()
        if abs(q) < Fraction(2)**exponent:
            exponent -= 1
        if not -1022 <= exponent <= 1023:
            raise ValueError("first-seed phase is outside the normal binary64 range")
        step = Fraction(2)**(exponent - 52)
        result.append(round(q / step) * step)
    return result


def released_record_inputs():
    """Read the first pair of tangent bounds and the four radii from the pinned Stage C replay."""
    notes = Path(__file__).resolve().parents[1] / "notes"

    def read(name, sha):
        compressed = (notes / name).read_bytes()
        if hashlib.sha256(compressed).hexdigest() != sha:
            raise ValueError(f"unexpected release input {name}")
        data = json.loads(gzip.decompress(compressed))
        if data["atlas_sha256"] != EXPECTED_SHA256:
            raise ValueError(f"unexpected atlas in {name}")
        return data

    bounds = read("atlas-tangent-norm-bounds.json.gz", "dcd9eb789eacbda82b61395bc54d13b49ec55b38779e8354ad27740a632e50df")
    graph = read("seed0-stagec-geometry.json.gz", "32c299471d913e8acee3c56cea4bfc4c093443a1de3d83e53cba3c9abf7d2072")
    if graph["index"] != 0 or graph["upstream"] != bounds["upstream"]:
        raise ValueError("first-seed records have different origins")
    return bounds["bounds"][0], graph["args_hex"]


def generate():
    record = load_cert(ATLAS)["seeds"][0]
    if (record["o"], record["k"], record["gauge"]) != (1, 4, "hor"):
        raise ValueError("first record has a different orientation, parameter dimension or gauge")
    (col, full), radii = released_record_inputs()
    return f"""module
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstPhysicalWitness
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstRoundedCenter
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas
open Neighborhood.Seed0
namespace ReleasedFirstSeedInputCheck

-- The released U is stored by matrix row, matrix column, then tangent parameter.
example : ∀ i : Fin 4, Center.Seed0.horizontalTheta i =
    ({array(record['theta0'], [4])}) i := by decide +kernel

example : ∀ i j : Fin 4, originalFrame i j =
    ({array(record['Mth'], [4, 4])}) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

example : ∀ i j : Fin 6, StoredJacobian.Seed0.stored i j =
    ({array(record['P'], [6, 6])}) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

example : ∀ (i j : Fin 6) (a : Fin 4), FirstTangent.storedU (i, j) a =
    ({array(record['U'], [6, 6, 4])}) i j a := by decide +kernel

example : originalRadius = {literal(record['r'])} ∧
    WholeBall.Seed0.calibrated.budget = {literal(record['n'])} := by decide +kernel

example : ∀ i j : Fin 6, FirstRoundedCenter.stored i j =
    ({array(released_centers(record['P']), [6, 6])}) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

open FirstRecordFrame

example : (frame.t : ℚ) / frame.den = {literal(col)} ∧
    (frame.lam : ℚ) / frame.den = {literal(full)} ∧
    gridH = {literal(radii['rH'])} ∧ gridN = {literal(radii['nN'])} ∧
    gridCol = {literal(radii['rcol'])} ∧ gridF = {literal(radii['rF'])} := by decide +kernel

end ReleasedFirstSeedInputCheck
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="output Lean file in the prepared OQ worktree")
    args = parser.parse_args()
    args.output.write_text(generate(), encoding="utf-8")
