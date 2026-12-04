"""Generate the final scalar whole-ball regression from retained exact source dyadics."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
from capture_atlas_center_sides import rational, COMMIT
from check_seed_atlas_cap_rows import EXPECTED_SHA256

FIELDS = {"tau":"tau","u":"u","x":"x","beta":"beta","c":"c","d":"d","l3":"L3","a2":"a2",
          "l3a":"L3a","t3":"t3","t4":"t4","l5":"L5","gapP":"ep","gapU":"eu"}


def export(path):
    rec = json.loads(path.read_text())
    if (rec["source_commit"],rec["source_atlas_sha256"],rec["seed_index"]) != (COMMIT,EXPECTED_SHA256,0):
        raise ValueError("unexpected source record")
    values = {k:Fraction.from_float(float.fromhex(rec[h])) for k,h in (("r","r_hex"),("budget","n_hex"))}
    values.update({k:rational(rec["intervals"][v][1]) for k,v in FIELDS.items()})
    result = """module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBall
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedZeroFrame

/-!
# Exact source bounds for the first whole-ball correction
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed0

def source : Bounds where
"""
    for k,v in values.items():
        result += f"  {k} := {v.numerator} / {v.denominator}\n"
    return result + """
theorem source_passes : source.passes = true := by decide +kernel
theorem source_radius : source.r = Neighborhood.Seed0.originalRadius := by decide +kernel
theorem source_margins : source.rate < 183/1000 ∧ source.error < 72/10000 ∧ 96/10000 < source.budget := by
  decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed0
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    args.output.write_text(export(args.witness))
