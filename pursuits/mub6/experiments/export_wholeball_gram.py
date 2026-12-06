"""Turn source Jacobian and left-inverse witnesses into exact Lean matrices."""
import argparse
import gzip
import json
from pathlib import Path
from capture_atlas_center_sides import COMMIT
from check_seed_atlas_cap_rows import EXPECTED_SHA256


def export(path, seed_index=0):
    rec = json.loads(gzip.decompress(path.read_bytes()))
    if (rec["upstream_commit"],rec["source_atlas_sha256"],rec["seed_index"]) != (COMMIT,EXPECTED_SHA256,seed_index):
        raise ValueError("unexpected seed Jacobian data")
    out = """module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalGram
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The first seed's normal-Jacobian component box
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0

open Matrix
"""
    for name, field, denominator, m, n in (("reference","reference_scaled_4096",4096,"K","N"),
            ("left","left_scaled_64",64,"N","K")):
        rows = ["!["+", ".join(map(str,row))+"]" for row in rec[field]]
        out += f"\ndef {name}Int : Matrix {m} {n} ℤ := Matrix.of ![\n  "+",\n  ".join(rows)+"]\n"
        out += f"def {name} (i : {m}) (j : {n}) : ℚ := ({name}Int i j : ℚ)/{denominator}\n"
    result = out + """
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem good_box : good left reference := by decide +kernel

theorem enclosed_gram (a : Matrix K N ℝ) (ha : ∀ k j, |lift reference k j-a k j| ≤ 1/256) :
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 :=
  gram_inverse good_box a ha

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0
"""
    if seed_index != 0:
        result = result.replace("NormalGram.Seed0", f"NormalGram.Seed{seed_index}").replace("The first seed's normal-Jacobian component box", f"Seed {seed_index} normal-Jacobian component box")
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int,default=0)
    a=p.parse_args()
    a.output.write_text(export(a.input,a.seed))
