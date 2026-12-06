"""Generate a release-bound normal-rank witness around the first stored horizontal phase matrix."""
import argparse
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from check_seed_atlas_cap_rows import ATLAS
from cover_seed_atlas_spheres import load_cert
from export_atlas_center_trig import rounded, pair
from export_atlas_frozen_basis import invert, vector

SCALE = 2**16
D = 2**84


def data(raw=None, *, jacobian_scale=1, left_denominator=64, require_rank=True):
    """Return a dyadic left preconditioner for the rescaled physical Jacobian."""
    if raw is None:
        raw = load_cert(ATLAS)["seeds"][0]
    if jacobian_scale <= 0 or left_denominator <= 0:
        raise ValueError("the Jacobian scale and preconditioner denominator must be positive")
    p = [F.from_float(float.fromhex(x)) for x in raw["P"]]
    pairs = list(combinations(range(6),2))
    angles = [[p[6*i+k]-p[6*i]-p[6*l+k]+p[6*l] for k in range(6)] for i,l in pairs]
    unique = sorted(set().union(*angles))
    def trace(z):
        t = z/2**16
        first = c,s = rounded(D*(1-t*t/2)),rounded(D*(t-t**3/6))
        for _ in range(16):
            if not (abs(c)<=D and abs(s)<=D):
                raise ValueError("an exact doubling trace escapes the bounded component range")
            c,s=(c*c-s*s+D//2)//D,(2*c*s+D//2)//D
        return first,(c,s),(rounded(F(c*SCALE,D)),rounded(F(s*SCALE,D)))
    traces = dict((v,trace(v)) for v in unique)
    free = [(i,j) for i in range(1,6) for j in range(1,6) if not (i<=2 and j<=2)]
    bare = []
    for imag in (False,True):
        for (i,l), row in zip(pairs,angles):
            coeff = [traces[z][2][0] if imag else -traces[z][2][1] for z in row]
            bare.append([(int(i==a)-int(l==a))*(6*coeff[b]-sum(coeff)) for a,b in free])
    if not require_rank:
        return p,pairs,angles,unique,traces,bare,None
    scaled = [[F(x,6*SCALE) for x in r] for r in bare]
    mt = list(zip(*scaled))
    gram = [[sum(x*y for x,y in zip(a,b)) for b in mt] for a in mt]
    inv = invert(gram)
    left = [[round(F(left_denominator, jacobian_scale)*sum(x*y for x,y in zip(a,b))) for b in scaled] for a in inv]
    defect = [sum(abs(F(i==j)-sum(F(x,left_denominator)*jacobian_scale*y for x,y in zip(lcol,mcol))) for j,mcol in enumerate(mt))
              for i,lcol in enumerate(left)]
    if max(defect)>=F(1,3) or max(sum(map(abs,r)) for r in left)>5*left_denominator:
        raise ValueError("preconditioner does not meet the robust Gershgorin test")
    return p,pairs,angles,unique,traces,bare,left


def export(seed_index=0, *, angles_only=False):
    if not 0<=seed_index<2775:raise ValueError("invalid original seed")
    p,pairs,angles,unique,traces,bare,left=data(None if seed_index==0 else load_cert(ATLAS)["seeds"][seed_index], require_rank=not angles_only)
    out = ["""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobian
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenBasis
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The genuine first stored phase matrix and its 76 distinct short angle traces
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian.Seed0

open QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram
"""]
    def tab(name,typ,rows):
        out.append(f"def {name} : {typ} := Matrix.of ![\n  "+",\n  ".join(map(vector,rows))+"]\n")
    def frac(q): return f"({q.numerator}/{q.denominator})"
    tab("stored","Matrix (Fin 6) (Fin 6) ℚ",[[frac(z) for z in p[6*i:6*i+6]] for i in range(6)])
    for i,z in enumerate(unique):
        first,last,coarse=traces[z]
        out.append(f"def a{i} : Short := ⟨{frac(z)}, {pair(first)}, {pair(last)}, {pair(coarse)}⟩")
    tab("angles","Matrix (Fin 15) (Fin 6) Short",[[f"a{unique.index(z)}" for z in row] for row in angles])
    tab("bareInt","Matrix K N ℤ",bare)
    if not angles_only:
        tab("leftInt","Matrix N K ℤ",left)
    out.append("""
def reference (i : K) (j : N) : ℚ := (bareInt i j:ℚ)/(6*65536)
def left (i : N) (j : K) : ℚ := (leftInt i j:ℚ)/64

set_option maxRecDepth 100000
set_option maxHeartbeats 7000000

theorem short_ok : ∀ p k, (angles p k).check=true := by decide +kernel
theorem angle_ok : ∀ p k, (angles p k).angle=angle stored p k := by decide +kernel
theorem reference_ok : ∀ i j, reference i j = linearGram (fun i k => (angles (rowIndex i) k).coeff (isImag i)) i j := by
  decide +kernel
theorem left_ok : good left reference := by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian.Seed0
""")
    result="\n".join(out)
    if angles_only:
        # The direct C1 route proves rank at its actual physical center with
        # a different certificate. Here we retain only the stored P and trig
        # trace facts consumed by the center gauge, without claiming left_ok.
        result=result.replace("def left (i : N) (j : K) : ℚ := (leftInt i j:ℚ)/64\n","")
        result=result.replace("theorem left_ok : good left reference := by decide +kernel\n","")
        assert "leftInt" not in result and "left_ok" not in result
    if seed_index!=0:
        result=result.replace("StoredJacobian.Seed0",f"StoredJacobian.Seed{seed_index}").replace("The genuine first stored phase matrix and its 76 distinct short angle traces",f"Seed {seed_index} stored phase matrix and its {len(unique)} distinct short angle traces")
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int,default=0)
    p.add_argument("--angles-only",action="store_true",help="emit the physical stored-angle facts only; no stored rank claim")
    args=p.parse_args()
    args.output.write_text(export(args.seed,angles_only=args.angles_only))
