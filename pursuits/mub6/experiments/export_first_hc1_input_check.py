"""Generate a Lean check of the exact released inputs consumed by the seed-zero phase witness."""
import argparse
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS, decode_dyadic
from cover_seed_atlas_spheres import load_cert


def literal(value):
    """Translate a hexadecimal dyadic to Lean's exact rational syntax."""
    q = decode_dyadic(value)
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


def generate():
    record = load_cert(ATLAS)["seeds"][0]
    if (record["o"], record["k"], record["gauge"]) != (1, 4, "hor"):
        raise ValueError("first record has a different orientation, parameter dimension or gauge")
    return f"""module
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstPhysicalWitness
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

end ReleasedFirstSeedInputCheck
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="output Lean file in the prepared OQ worktree")
    args = parser.parse_args()
    args.output.write_text(generate(), encoding="utf-8")
