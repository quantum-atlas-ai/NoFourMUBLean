"""Render the original seed-zero binary64 frame and its radius as exact rationals."""
import argparse
from fractions import Fraction
from pathlib import Path
from check_seed_atlas_cap_rows import ATLAS
from cover_seed_atlas_spheres import load_cert

ROOT=Path(__file__).resolve().parents[3]
FILE=ROOT/"QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSeedZeroFrame.lean"

def q(raw):
    x=Fraction.from_float(float.fromhex(raw))
    return f"({x.numerator} / {x.denominator})"

def export():
    row=load_cert(ATLAS)["seeds"][0]
    rows=["!["+", ".join(q(x) for x in row["Mth"][4*i:4*i+4])+"]" for i in range(4)]
    return """module

public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The unmodified source seed-zero frame as exact rationals
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood.Seed0

def originalFrame : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![
  """+",\n  ".join(rows)+"]\n\ndef originalRadius : ℚ := "+q(row["r"])+"""

theorem frame_row_bound (i : Fin 4) : (∑ j, |originalFrame i j|) ≤ 2 := by
  have h : ∀ k, (∑ j, |originalFrame k j|) ≤ 2 := by decide +kernel
  exact h i

end QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood.Seed0
"""

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path,default=FILE)
    args=p.parse_args()
    args.output.write_text(export())
