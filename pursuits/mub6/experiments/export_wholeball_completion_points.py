"""Rebuild the 36 center entries, the approximate right inverse, and the actual interval tests."""
import argparse
import json
from pathlib import Path
from capture_atlas_center_sides import COMMIT
from check_seed_atlas_cap_rows import EXPECTED_SHA256
from export_atlas_frozen_basis import vector


def export(path,seed_index=0):
    data=json.loads(path.read_text())
    if (data["upstream_commit"],data["source_atlas_sha256"],data["seed_index"],data["scale"]) != (COMMIT,EXPECTED_SHA256,seed_index,2**31):
        raise ValueError("unexpected completion center source")
    out=["""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasForcedCompletion
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The first center's proposed full matrix and exact right-inverse residuals
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0

open Matrix Orientation

abbrev I6 := Fin 6
"""]
    for name,field,typ in (("center","completion","I6"),("y","right_preconditioner","I")):
        for part,letter in enumerate(("Re","Im")):
            rows=[[z[part] for z in row] for row in data[field]]
            out.append(f"def {name}{letter} : Matrix {typ} {typ} ℤ := Matrix.of ![\n  "+",\n  ".join(map(vector,rows))+"]\n")
    out.append("""
def rat (a : ℤ) : ℚ := (a:ℚ)/2^31
def top (i : I) : I6 := Fin.castAdd 3 i
def bottom (i : I) : I6 := Fin.natAdd 3 i

def centerBox (eps : ℚ) (i j : I6) : CBox := boxOf (rat (centerRe i j)) (rat (centerIm i j)) eps
def centerValue (i j : I6) : ℂ := point (rat (centerRe i j)) (rat (centerIm i j))
def eBox : BoxMat := fun i j => centerBox (1/2^29) (top i) (top j)
def bBox : BoxMat := fun i j => centerBox (1/2^29) (top i) (bottom j)
def cBox : BoxMat := fun i j => centerBox (1/2^29) (bottom i) (top j)
def dBox : BoxMat := fun i j => centerBox 0 (bottom i) (bottom j)
def yBox : BoxMat := fun i j => boxOf (rat (yRe i j)) (rat (yIm i j)) 0
def dValue : Mat := fun i j => centerValue (bottom i) (bottom j)
def yValue : Mat := fun i j => point (rat (yRe i j)) (rat (yIm i j))

theorem d_value_mem : InBox dBox dValue := fun i j => point_mem (rat (centerRe (bottom i) (bottom j))) (rat (centerIm (bottom i) (bottom j)))
theorem y_value_mem : InBox yBox yValue := fun i j => point_mem (rat (yRe i j)) (rat (yIm i j))

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem residual_test : ∀ i j, mag (zeroBox-abox cBox (adjBox eBox) i j-abox dBox (adjBox bBox) i j)≤1/2^20 :=
  by decide +kernel
theorem inverse_size : ∀ i j, mag (yBox i j)≤1 := by decide +kernel
theorem inverse_residual : ∀ i j, mag (identityBox i j-abox (adjBox bBox) yBox i j)≤1/24 := by decide +kernel

theorem forced_in_box (b c e : Mat) (hb : InBox bBox b) (hc : InBox cBox c)
    (he : InBox eBox e) (det : IsUnit (bᴴ).det) :
    ∀ i j, ‖forced b c e i j-dValue i j‖≤4*((1:ℝ)/2^20) :=
  boxed_near e b c eBox bBox cBox dBox yBox dValue yValue he hb hc d_value_mem y_value_mem
    det residual_test inverse_size inverse_residual

end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0
""")
    result="\n".join(out)
    if seed_index!=0:
        result=result.replace("ForcedCompletion.Seed0",f"ForcedCompletion.Seed{seed_index}").replace("The first center's proposed full matrix",f"Seed {seed_index} proposed full matrix")
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("output",type=Path)
    a=parser.parse_args()
    a.output.write_text(export(a.input))
