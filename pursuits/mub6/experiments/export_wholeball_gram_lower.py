"""Export exact rational LDL-transpose factors for the first fixed 30 by 21 source Jacobian."""
import argparse
from fractions import Fraction as F
import gzip
import json
from pathlib import Path
from capture_atlas_center_sides import COMMIT
from check_seed_atlas_cap_rows import EXPECTED_SHA256
from export_atlas_frozen_basis import vector


def export(path):
    data=json.loads(gzip.decompress(path.read_bytes()))
    if (data["upstream_commit"],data["source_atlas_sha256"],data["seed_index"])!=(COMMIT,EXPECTED_SHA256,0):
        raise ValueError("unexpected source for Gram lower bound")
    m=[[F(x,4096) for x in row] for row in data["reference_scaled_4096"]]
    n=len(m[0])
    gram=[[sum(row[i]*row[j] for row in m) - (F(9,16) if i==j else 0) for j in range(n)] for i in range(n)]
    l=[[F(i==j) for j in range(n)] for i in range(n)]
    d=[]
    for j in range(n):
        pivot=gram[j][j]-sum(l[j][k]**2*d[k]for k in range(j))
        if pivot<=0:
            raise ValueError("the proposed squared singular-value lower bound failed")
        d.append(pivot)
        for i in range(j+1,n):
            l[i][j]=(gram[i][j]-sum(l[i][k]*l[j][k]*d[k] for k in range(j)))/pivot
    if any(gram[i][j]!=sum(l[i][k]*l[j][k]*d[k] for k in range(n)) for i in range(n) for j in range(n)):
        raise ValueError("incorrect exact LDL transpose")
    def rat(z):
        if z.denominator==1:return str(z.numerator)
        return f"({z.numerator}/{z.denominator})"
    return """module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalGramData
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Exact Gram lower bound of the first finite reference Jacobian
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0

def pivots : N → ℚ := """ + vector(map(rat,d)) + """
def lower : Matrix N N ℚ := Matrix.of ![
  """ + ",\n  ".join(vector(map(rat,row)) for row in l) + """]

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem pivots_positive : ∀ i, 0 < pivots i := by decide +kernel

theorem reference_ldl : ∀ i j,
    (∑ k, reference k i*reference k j) - (if i=j then (9/16:ℚ) else 0) =
      ∑ k, lower i k*pivots k*lower j k := by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0
"""


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args();a.output.write_text(export(a.input))
